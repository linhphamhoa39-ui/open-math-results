
import SparseTuran.PackingLarge.Kernel.BVS.Unsat
import Lean

/-!
# Driver: re-prove `bv_decide` facts with the kernel-checked pipeline

For a `bv_decide` proof `Reflect.unsat_of_verifyBVExpr_eq_true E C ax` (or a module axiom
`ax : verifyBVExpr E C = true`), compiled code (untrusted):
1. runs `BVS.blastBool` on `E` and writes the CNF `cnfOf` as DIMACS;
2. calls CaDiCaL for an LRAT proof, keeps the steps that reach the empty clause, renumbers them, and
   annotates every hint with the variable it makes unit;
3. defines the leaf tree `T` (gate descriptors for the original clauses, then the learned clauses)
   and the hint lists, in chunks.

The kernel then checks `check4 E T D H L` (one declaration: bit-blasting, well-formedness, `T` holds
the CNF), each chunk of steps with `chkUR` (one declaration per chunk) and the empty clause, and the
pieces are assembled with `BVS.bvs_unsat4` into a proof of `E.Unsat`.

Commands: `bvs4_kernelize thm` adds `thm.bvs4` with the statement of `thm`; `bvs4_module M` converts
every `bv_decide` axiom of an imported module `M` and re-proves the theorems of `M` that use them;
`bvs4_prep_module` / `bvs4_chunk` / `bvs4_assemble_module` do the same in shards (see below).

The SAT solver is CaDiCaL: by default the `cadical` executable in the directory of the running `lean`
executable (Lean toolchains ship it for `bv_decide`), or the path in the option `bvs4.cadical`. It is
run through the `timeout` command as `timeout <bvs4.timeout> cadical <cnf> <lrat> --lrat
--binary=true --quiet --shrink=0 --unsat`; its two files are written to `bvs4.workdir` (default: the
current directory) and removed afterwards unless `bvs4.keepFiles` is set.
-/
open Lean Meta Elab Command Std.Tactic.BVDecide

namespace BVS.Driver4

register_option bvs4.chunk : Nat := { defValue := 2000, descr := "maximal LRAT steps per declaration" }
register_option bvs4.chunkHints : Nat := { defValue := 20000, descr := "maximal hints per declaration" }
register_option bvs4.timeout : Nat := { defValue := 600, descr := "SAT solver timeout (s)" }
register_option bvs4.log : String := { defValue := "", descr := "progress log file (appended)" }
register_option bvs4.workdir : String := { defValue := "", descr := "directory for DIMACS/LRAT files" }
register_option bvs4.keepFiles : Bool := { defValue := false, descr := "keep the DIMACS/LRAT files" }
register_option bvs4.cadical : String :=
  { defValue := "", descr := "path of the cadical executable (default: next to the lean executable)" }

def logLine (msg : String) : CoreM Unit := do
  let path := bvs4.log.get (← getOptions)
  if path != "" then
    let h ← IO.FS.Handle.mk path .append
    h.putStrLn s!"[{(← IO.monoMsNow)}] {msg}"
    h.flush

/-! ## Terms for data -/

def boolE (b : Bool) : Expr := if b then mkConst ``Bool.true else mkConst ``Bool.false
def natTy : Expr := mkConst ``Nat
def litTy : Expr := mkApp2 (mkConst ``Prod [0, 0]) natTy (mkConst ``Bool)
def clTy : Expr := mkApp (mkConst ``List [0]) litTy
def hintTy : Expr := mkApp2 (mkConst ``Prod [0, 0]) natTy natTy
def hintsTy : Expr := mkApp (mkConst ``List [0]) hintTy
def stepsTy : Expr := mkApp (mkConst ``List [0]) hintsTy

def listE (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) ty x acc) (mkApp (mkConst ``List.nil [0]) ty)

def clauseE (c : List (Nat × Bool)) : Expr :=
  listE litTy (c.map fun (v, b) => mkApp4 (mkConst ``Prod.mk [0, 0]) natTy (mkConst ``Bool) (mkRawNatLit v) (boolE b))

def hintsE (hs : List (Nat × Nat)) : Expr :=
  listE hintTy (hs.map fun (a, b) => mkApp4 (mkConst ``Prod.mk [0, 0]) natTy natTy (mkRawNatLit a) (mkRawNatLit b))

/-- The clause trie: the subtree whose relative key `j` is the absolute key `a * j + b`. -/
partial def trieE (m : Std.HashMap Nat (List (Nat × Bool))) (maxKey : Nat) : Expr :=
  go 1 0
where
  go (a b : Nat) : Expr :=
    if b > maxKey then mkApp (mkConst ``BVS.NT.nil) clTy
    else
      let v := match m.get? b with
        | some c => mkApp2 (mkConst ``Option.some [0]) clTy (clauseE c)
        | none => mkApp (mkConst ``Option.none [0]) clTy
      mkApp4 (mkConst ``BVS.NT.node) clTy v (go (2 * a) (a + b)) (go (2 * a) (2 * a + b))

instance : Inhabited Leaf := ⟨.cl []⟩

def ltTy : Expr := mkConst ``BVS.LTree
def leafTy : Expr := mkConst ``BVS.Leaf

def leafE : Leaf → Expr
  | .gt k l r j => mkApp4 (mkConst ``BVS.Leaf.gt) (mkRawNatLit k) (mkRawNatLit l) (mkRawNatLit r) (mkRawNatLit j)
  | .cl c => mkApp (mkConst ``BVS.Leaf.cl) (clauseE c)

/-- The perfect tree of depth `D` whose leaves are those with ids `0 … 2^D - 1`. -/
partial def treeE (m : Std.HashMap Nat Leaf) (maxKey D : Nat) : Expr := Id.run do
  let mut empties : Array Expr := #[mkApp (mkConst ``BVS.LTree.leaf) (mkApp (mkConst ``Option.none [0]) leafTy)]
  for _ in [0:D] do
    let e := empties.back!
    empties := empties.push (mkApp2 (mkConst ``BVS.LTree.node) e e)
  return go empties 0 D
where
  go (empties : Array Expr) (lo d : Nat) : Expr :=
    if lo > maxKey then empties[d]!
    else if d == 0 then
      match m.get? lo with
      | some c => mkApp (mkConst ``BVS.LTree.leaf) (mkApp2 (mkConst ``Option.some [0]) leafTy (leafE c))
      | none => empties[0]!
    else mkApp2 (mkConst ``BVS.LTree.node) (go empties lo (d - 1)) (go empties (lo + 2 ^ (d - 1)) (d - 1))

/-! ## SAT solving and the certificate -/

def dimacs (F : Array (List (Nat × Bool))) : String := Id.run do
  let maxv := F.foldl (fun m c => c.foldl (fun m (v, _) => max m v) m) 0
  let mut s := s!"p cnf {maxv + 1} {F.size}\n"
  for c in F do
    for (v, b) in c do
      s := s ++ (if b then s!"{v + 1} " else s!"-{v + 1} ")
    s := s ++ "0\n"
  return s

def cadicalPath : CoreM System.FilePath := do
  let p := bvs4.cadical.get (← getOptions)
  if p != "" then return System.FilePath.mk p
  return (← IO.appDir) / "cadical"

def removeQuietly (p : String) : IO Unit := do
  try IO.FS.removeFile p catch _ => pure ()

/-- Run CaDiCaL; returns the LRAT proof bytes on UNSAT. -/
def solve (F : Array (List (Nat × Bool))) (base : String) (timeout : Nat) : CoreM ByteArray := do
  let opts ← getOptions
  let dir := bvs4.workdir.get opts
  let dir := if dir == "" then "." else dir
  IO.FS.createDirAll dir
  let cnfPath := s!"{dir}/{base}.cnf"
  let lratPath := s!"{dir}/{base}.lrat"
  let keep := bvs4.keepFiles.get opts
  IO.FS.writeFile cnfPath (dimacs F)
  let out ← IO.Process.output { cmd := "timeout", args := #[toString timeout, (← cadicalPath).toString,
    cnfPath, lratPath, "--lrat", "--binary=true", "--quiet", "--shrink=0", "--unsat"] }
  unless out.stdout.startsWith "s UNSATISFIABLE" do
    unless keep do
      removeQuietly cnfPath
      removeQuietly lratPath
    throwError "bvs: the SAT solver did not report UNSAT (exit {out.exitCode}): {out.stdout.take 200}"
  let bytes ← IO.FS.readBinFile lratPath
  unless keep do
    removeQuietly cnfPath
    removeQuietly lratPath
  return bytes

def single (x : Nat) : Bool := x != 0 && (x &&& (x - 1)) == 0

def bitsOfClause (c : List (Nat × Bool)) : Nat × Nat :=
  c.foldl (fun (p : Nat × Nat) (v, b) => if b then (p.1 ||| (1 <<< v), p.2) else (p.1, p.2 ||| (1 <<< v))) (0, 0)

def ofLratLit (l : Int) : Nat × Bool := if l > 0 then (l.natAbs - 1, true) else (l.natAbs - 1, false)

structure Prepared where
  /-- learned clauses, ids `L+1, L+2, …`; the last one is empty -/
  learned : Array (List (Nat × Bool))
  /-- hints of each learned clause `(id, unit variable)` -/
  hints : Array (List (Nat × Nat))
  rat : Nat

/-- Keep the RUP steps that reach the empty clause, renumber them after the `L` original clauses,
and annotate every hint with the variable it makes unit (compiled replay of the kernel check). -/
def prepare (F : Array (List (Nat × Bool))) (acts : Array LRAT.IntAction) : Except String Prepared := Id.run do
  let L := F.size
  -- backward pass: the steps needed for the empty clause
  let mut needed : Std.HashSet Nat := {}
  let mut found := false
  let mut rat := 0
  for i in [0:acts.size] do
    let a := acts[acts.size - 1 - i]!
    match a with
    | .addEmpty id hints =>
      if !found then
        found := true; needed := needed.insert id
        for h in hints do needed := needed.insert h
    | .addRup id _ hints =>
      if found && needed.contains id then
        for h in hints do needed := needed.insert h
    | .addRat id _ _ _ _ =>
      if found && needed.contains id then rat := rat + 1
    | .del _ => pure ()
  if !found then return .error "no empty clause in the LRAT proof"
  if rat > 0 then return .error s!"{rat} RAT steps are needed (unsupported)"
  -- forward pass
  let mut store : Std.HashMap Nat (List (Nat × Bool)) := {}
  for i in [0:L] do store := store.insert (i + 1) F[i]!
  let mut ren : Std.HashMap Nat Nat := {}
  for i in [0:L] do ren := ren.insert (i + 1) (i + 1)
  let mut next := L + 1
  let mut learned : Array (List (Nat × Bool)) := #[]
  let mut hintsOut : Array (List (Nat × Nat)) := #[]
  for a in acts do
    let some (oid, cl, hints) := (match a with
      | .addRup id c h => some (id, c.toList.map ofLratLit, h)
      | .addEmpty id h => some (id, [], h)
      | _ => none) | continue
    unless needed.contains oid do continue
    let (cp, cn) := bitsOfClause cl
    let mut ann : Array (Nat × Nat) := #[]
    if (cp &&& cn) == 0 then
      let mut pa := cn
      let mut na := cp
      let mut done := false
      for h in hints do
        if done then break
        let some hid := ren.get? h | return .error s!"hint {h} of step {oid} is unknown"
        let some hc := store.get? hid | return .error s!"clause {hid} missing"
        let (hp, hn) := bitsOfClause hc
        if ((hp &&& pa) ||| (hn &&& na)) != 0 then continue   -- satisfied: useless
        let up := hp ^^^ (hp &&& (pa ||| na))
        let un := hn ^^^ (hn &&& (pa ||| na))
        -- annotation `k`: 0 conflict, `2u+1` positive unit `u`, `2u+2` negative unit `u`
        if up == 0 && un == 0 then ann := ann.push (hid, 0); done := true
        else if up == 0 && single un then ann := ann.push (hid, 2 * Nat.log2 un + 2); na := na ||| un
        else if un == 0 && single up then ann := ann.push (hid, 2 * Nat.log2 up + 1); pa := pa ||| up
        else continue   -- not unit: useless
      if !done then return .error s!"step {oid}: the replay found no conflict"
    store := store.insert next cl
    ren := ren.insert oid next
    next := next + 1
    learned := learned.push cl
    hintsOut := hintsOut.push ann.toList
    if cl.isEmpty then break
  return .ok { learned, hints := hintsOut, rat }

/-! ## Declarations -/

def addDefn (n : Name) (ty val : Expr) : CoreM Unit :=
  addDecl (.defnDecl { name := n, levelParams := [], type := ty, value := val, hints := .abbrev, safety := .safe })

/-- Add `n : e = true` proved by `rfl`, checked by the kernel; returns the time in ms. -/
def addTrueThm (n : Name) (e : Expr) : CoreM Nat := do
  let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) e (mkConst ``Bool.true)
  let pf := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let t0 ← IO.monoMsNow
  withOptions (fun o => o.set `Elab.async false) <|
    addDecl (.thmDecl { name := n, levelParams := [], type := ty, value := pf })
  return (← IO.monoMsNow) - t0

structure Stats where
  nodes : Nat := 0
  clauses : Nat := 0
  vars : Nat := 0
  steps : Nat := 0
  hints : Nat := 0
  chunks : Nat := 0
  solveMs : Nat := 0
  prepMs : Nat := 0
  defMs : Nat := 0
  baseMs : Nat := 0
  chunkMs : Nat := 0
  maxChunkMs : Nat := 0

/-- Prove `E.Unsat` (`E : BVLogicalExpr` closed); returns the proof term and statistics. -/
def proveUnsat (base : Name) (E : Expr) (bv : BVLogicalExpr) : MetaM (Expr × Stats) := do
  let opts ← getOptions
  let chunk := max 1 (bvs4.chunk.get opts)
  let mut st : Stats := {}
  unless supportedBool bv do throwError "bvs: unsupported constructors in {toString bv |>.take 300}"
  let (bst, out) := blastBool St.empty bv
  let F := (cnfOf bst.es out).toArray
  st := { st with nodes := bst.n, clauses := F.size,
                  vars := F.foldl (fun m c => c.foldl (fun m (v, _) => max m (v + 1)) m) 0 }
  logLine s!"{base}: {st.nodes} nodes, CNF {F.size} clauses, {st.vars} variables"
  let t1 ← IO.monoMsNow
  -- unique file names (several processes may share the work directory)
  let tag := s!"{base.toString.replace "." "_"}_{← IO.monoNanosNow}"
  let proof ← solve F tag (bvs4.timeout.get opts)
  let acts ← match LRAT.parseLRATProof proof with
    | .ok a => pure a
    | .error e => throwError "bvs: LRAT parse error {e}"
  let t2 ← IO.monoMsNow
  let prep ← match prepare F acts with
    | .ok p => pure p
    | .error e => throwError "bvs: {e}"
  let L := F.size
  let N := L + prep.learned.size
  st := { st with solveMs := t2 - t1, steps := prep.learned.size,
                  hints := prep.hints.foldl (fun a h => a + h.length) 0 }
  -- the clause trie
  let mut m : Std.HashMap Nat Leaf := {}
  let lv := (leavesOf bst.es out).toArray
  unless lv.size == L do throwError "bvs: leaf count mismatch"
  for i in [0:L] do m := m.insert (i + 1) lv[i]!
  for i in [0:prep.learned.size] do m := m.insert (L + 1 + i) (.cl prep.learned[i]!)
  let tName := base ++ `_bvs_T
  let D := Nat.log2 (N + 1) + (if 2 ^ Nat.log2 (N + 1) < N + 1 then 1 else 0)
  let H := 2 ^ D / 2
  addDefn tName ltTy (treeE m N D)
  -- hint chunks
  let mut cnames : Array (Name × Nat × Nat) := #[]   -- (name, start id, count)
  let maxH := max 1 (bvs4.chunkHints.get opts)
  let mut i := 0
  let mut k := 0
  while i < prep.hints.size do
    -- a chunk: at most `chunk` steps and (unless a single step) at most `maxH` hints
    let mut j := i
    let mut h := 0
    while j < prep.hints.size && j - i < chunk && (j == i || h + prep.hints[j]!.length ≤ maxH) do
      h := h + prep.hints[j]!.length
      j := j + 1
    let part := (prep.hints.extract i j).toList
    let nm := base ++ Name.mkSimple s!"_bvs_s{k}"
    addDefn nm stepsTy (listE hintsTy (part.map hintsE))
    cnames := cnames.push (nm, L + 1 + i, part.length)
    i := j
    k := k + 1
  let t3 ← IO.monoMsNow
  st := { st with prepMs := t3 - t2, defMs := t3 - t2, chunks := cnames.size }
  logLine s!"{base}: {prep.learned.size} steps, {st.hints} hints, {cnames.size} chunks; solve {st.solveMs} ms"
  -- kernel: the base check
  let T := mkConst tName
  let lookE := mkApp2 (mkConst ``BVS.look4) T (mkRawNatLit H)
  let baseE := mkApp5 (mkConst ``BVS.check4) E T (mkRawNatLit D) (mkRawNatLit H) (mkRawNatLit L)
  let msB ← addTrueThm (base ++ `_bvs_base) baseE
  st := { st with baseMs := msB }
  logLine s!"{base}: base check (bit-blast + CNF + trie agreement) {msB} ms"
  -- kernel: the chunks
  let mut chain : Option Expr := none
  let mut cur := L + 1
  for (nm, s, cnt) in cnames do
    let thm := base ++ Name.mkSimple s!"{nm.getString!}_ok"
    let ms ← addTrueThm thm (mkApp3 (mkConst ``BVS.chkUR) lookE (mkRawNatLit s) (mkConst nm))
    st := { st with chunkMs := st.chunkMs + ms, maxChunkMs := max st.maxChunkMs ms }
    let c := mkApp4 (mkConst ``BVS.chkUR_sound) lookE (mkConst nm) (mkRawNatLit s) (mkConst thm)
    -- c : ChainOK T s (s + length) ; state it with literal endpoints
    let e := s + cnt
    chain := some <| match chain with
      | none => c
      | some ch => mkApp6 (mkConst ``BVS.ChainL.trans) lookE (mkRawNatLit (L + 1)) (mkRawNatLit cur) (mkRawNatLit e) ch c
    cur := e
    logLine s!"{base}: chunk {nm} ({cnt} steps from id {s}) {ms} ms"
  let some ch := chain | throwError "bvs: no steps"
  let msE ← addTrueThm (base ++ `_bvs_empty)
    (mkApp4 (mkConst ``BVS.stepEmpty4) T (mkRawNatLit D) (mkRawNatLit H) (mkRawNatLit N))
  let pf := mkAppN (mkConst ``BVS.bvs_unsat4) #[E, T, mkRawNatLit D, mkRawNatLit H, mkRawNatLit L, mkRawNatLit N,
    mkConst (base ++ `_bvs_base), ch, mkConst (base ++ `_bvs_empty)]
  let _ := msE
  return (pf, st)

def Stats.summary (s : Stats) : String :=
  s!"{s.nodes} nodes, {s.clauses} clauses, {s.vars} vars; {s.steps} steps, {s.hints} hints, {s.chunks} chunks; " ++
  s!"solve {s.solveMs} ms, prep+defs {s.defMs} ms; kernel: base {s.baseMs} ms, chunks {s.chunkMs} ms (max {s.maxChunkMs} ms)"

/-! ## Finding `bv_decide` proofs -/


end BVS.Driver4
