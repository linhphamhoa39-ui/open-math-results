import SparseTuran.PackingLarge.Kernel.BVS.Driver.Core
import SparseTuran.PackingLarge.Kernel.BVS.SplitBase

open Lean Meta Elab Std.Tactic.BVDecide
namespace BVS.Driver6
open BVS.Driver4

def entTy : Expr := mkConst ``BVS.Ent
def entE : Ent → Expr
  | .gate k l r => mkApp3 (mkConst ``Ent.gate) (mkRawNatLit k) (mkRawNatLit l) (mkRawNatLit r)
  | .atom k v i => mkApp3 (mkConst ``Ent.atom) (mkRawNatLit k) (mkRawNatLit v) (mkRawNatLit i)
def esTy : Expr := mkApp (mkConst ``List [0]) entTy
def trueE : Expr := mkConst ``Bool.true
def reflTrue : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) trueE

def nSeg (base : Name) (j : Nat) : Name := base ++ Name.mkSimple s!"_bvs_seg{j}"
def nSegOk (base : Name) (j : Nat) : Name := base ++ Name.mkSimple s!"_bvs_g{j}"

/-- `seg_j ++ (… ++ (seg_1 ++ []))`. -/
def esAfter (base : Name) : Nat → Expr
  | 0 => mkApp (mkConst ``List.nil [0]) entTy
  | j + 1 => mkApp3 (mkConst ``List.append [0]) entTy (mkConst (nSeg base (j + 1))) (esAfter base j)

def nGates (seg : List Ent) : Nat := seg.foldl (fun a e => match e with | .gate .. => a + 1 | .atom .. => a) 0

/-- The node bounds and clause-tree range belonging to one segment. -/
private structure Segment where
  bound : Nat
  previous : Nat
  startKey : Nat
  leaves : Nat
  deriving Inhabited

def proveSplit (base : Name) (E : Expr) (bv : BVLogicalExpr) : MetaM (Expr × Stats) := do
  let S := 350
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
  let mut lookup : Std.HashMap Nat Leaf := {}
  let lv := (leavesOf bst.es out).toArray
  unless lv.size == L do throwError "bvs: leaf count mismatch"
  for i in [0:L] do lookup := lookup.insert (i + 1) lv[i]!
  for i in [0:prep.learned.size] do lookup := lookup.insert (L + 1 + i) (.cl prep.learned[i]!)
  let tName := base ++ `_bvs_T
  let D := Nat.log2 (N + 1) + (if 2 ^ Nat.log2 (N + 1) < N + 1 then 1 else 0)
  let H := 2 ^ D / 2
  addDefn tName ltTy (treeE lookup N D)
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
  -- segments: segment `j` holds nodes `1 + (j-1)·S … min(1 + j·S, n) - 1`, newest first
  let n := bst.n
  let m := (n - 1 + S - 1) / S
  let mut segments : Array Segment := #[]
  let mut lo := 3
  for j in [1:m + 1] do
    let b := min (1 + j * S) n
    let bprev := 1 + (j - 1) * S
    let seg := (bst.es.drop (n - b)).take (b - bprev)
    unless seg.length == b - bprev do throwError "bvs6: segment {j} has {seg.length} entries, expected {b - bprev}"
    addDefn (nSeg base j) esTy (listE entTy (seg.map entE))
    let len := 3 * nGates seg
    segments := segments.push ⟨b, bprev, lo, len⟩
    lo := lo + len
  let lenG := lo - 3
  unless lenG + 2 == L do throwError "bvs6: {lenG} gate leaves and 2, but {L} clauses"
  let T := mkConst tName
  let lookE := mkApp2 (mkConst ``BVS.look4) T (mkRawNatLit H)
  let start ← IO.monoMsNow
  let es := esAfter base m
  let _ ← addTrueThm (base ++ `_bvs_blast) (mkApp4 (mkConst ``BVS.blastCk) E es (mkRawNatLit n) (mkRawNatLit out))
  let lit := mkRawNatLit
  let mut acc := mkApp3 (mkConst ``BVS.entsOK_nil) T (lit H) (lit 1)
  let mut passed := 0
  for j in [1:m + 1] do
    let ⟨b,bp,key,len⟩ := segments[j-1]!
    let seg := mkConst (nSeg base j)
    let _ ← addTrueThm (nSegOk base j) (mkAppN (mkConst ``BVS.segOK) #[T,lit D,lit key,seg,lit b,lit bp,lit len])
    acc := mkAppN (mkConst ``BVS.acc_step) #[T, lit D, lit H, reflTrue, seg, esAfter base (j-1),
      lit b, lit bp, lit passed, lit len, lit key, reflTrue, acc, mkConst (nSegOk base j)]
    passed := passed + len
  st := { st with baseMs := (← IO.monoMsNow) - start }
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
  let pf := mkAppN (mkConst ``BVS.bvs_unsat5) #[E, T, lit D, lit H, lit L, lit N, lit n, lit out, lit lenG,
    es, mkConst (base ++ `_bvs_blast), reflTrue, acc, reflTrue, reflTrue, ch, mkConst (base ++ `_bvs_empty)]
  let _ := msE
  return (pf, st)

end BVS.Driver6
