import OneGray.Compiler

namespace OneGray

/-- Literal lists of words and the compressed implementation interpret the same
finite formulas for the published order. The integer is the binary word read
with its rightmost digit in the units position. -/
inductive Expr where
  | empty
  | word (x : Nat)
  | previousZ (width : Nat)
  | previousW
  | append (a b : Expr)
  | prepend (increment : Nat) (a : Expr)
  | rev (a : Expr)
  | first (a : Expr)
  | tail (a : Expr)

def Expr.literal (z : Nat → List Int) (w : List Int) : Expr → List Int
  | .empty => []
  | .word x => [x]
  | .previousZ k => z k
  | .previousW => w
  | .append a b => a.literal z w ++ b.literal z w
  | .prepend v a => (a.literal z w).map ((v : Int)+·)
  | .rev a => (a.literal z w).reverse
  | .first a => (a.literal z w).take 1
  | .tail a => (a.literal z w).tail

def Expr.compile (z : Nat → Result Stream) (w : Result Stream) : Expr → Result Stream
  | .empty => none
  | .word x => singleton x
  | .previousZ k => z k
  | .previousW => w
  | .append a b => merge (a.compile z w) (b.compile z w)
  | .prepend v a => translate v (a.compile z w)
  | .rev a => reverseSummary reverse (a.compile z w)
  | .first a => headSummary (a.compile z w)
  | .tail a => tailSummary (a.compile z w)

theorem Expr.correct (q : Expr) {z z' w w'} (hz : ∀ k, flatten (z k)=observe (z' k))
    (hw : flatten w=observe w') : flatten (q.compile z w)=observe (q.literal z' w') := by
  induction q with
  | empty => rfl
  | word x => rfl
  | previousZ k => exact hz k
  | previousW => exact hw
  | append a b ha hb => rw [compile,literal,flatten_merge,observe_append,ha,hb]
  | prepend v a ha => rw [compile,literal,flatten_translate,observe_translate,ha]
  | rev a ha => rw [compile,literal,flatten_reverse,observe_reverse,ha]
  | first a ha => exact head_correct _ _ ha
  | tail a ha => exact tail_correct _ _ ha

def parts (xs : List Expr) : Expr := xs.foldl Expr.append .empty
def upto (k : Nat) := (List.range k).map (·+1)
def orient (a : Expr) (i : Nat) := if i%2=0 then a else a.rev

/-- Prefix exactly 'width' bits, ending in 'j' ones. The leading zeros in
that prefix do not change its integer value. k is the width of the suffix. -/
def block (_width j k : Nat) (e : Expr) :=
  Expr.prepend ((2^j-1)*2^k) e

def prefixedZ (width j k : Nat) := block width j k (.previousZ k)

/-- The displayed Delta recurrences of Lemmas 4 and 5. -/
def delta (m r : Nat) : Expr := Id.run do
  if r=3 then return prefixedZ 3 1 (m-3)
  if r%4=1 && r != m-1 then
    let left := (upto ((r-3)/2)).map fun j =>
      block (r-1) j (m-r+1) (orient (.previousZ (m-r+1)) j)
    let right := (upto ((r-1)/2)).map fun j =>
      block r j (m-r) (orient (.previousZ (m-r)) j)
    return .append (parts left) (parts right).rev
  if r=m-1 then
    let js := upto ((m-4)/2)
    let left := js.map fun j => prefixedZ (m-2) j 2
    let middle := prefixedZ (m-1) ((m-2)/2) 1
    let pairs := js.map fun j =>
      orient (.append (prefixedZ m (j+1) 0) (prefixedZ (m-1) j 1)) (if r%4=1 then j-1 else j)
    let path := parts (left ++ [middle,(parts pairs).rev])
    return if r%4=1 then .append path (prefixedZ m 1 0) else path
  if r=m-2 then
    let left := (upto ((m-5)/2)).map fun j =>
      block (r-1) j 3 (orient (.previousZ 3) (j-1))
    let right := (upto ((m-3)/2)).map fun j => prefixedZ r j 2
    return .append (parts left) (parts right).rev
  if r=m then
    let left := (upto ((m-3)/2)).map fun j => prefixedZ (m-1) j 1
    let right := (upto ((m-1)/2)).map fun j => prefixedZ m j 0
    return .append (parts left) (parts right).rev
  let a := (r-3)/2
  let K := fun j => prefixedZ (r-1) j (m-r+1)
  let L := fun j => prefixedZ r j (m-r)
  let heads := (upto (a+1)).map fun i => (L i).first
  let body := (upto a).reverse.map fun i => orient (.append (L (i+1)).tail (K i)) i
  return parts (heads ++ body ++ [(L 1).tail])

/-- Theorem 3 in the four congruence classes of the word length. -/
def zeroRule (m : Nat) : Expr := Id.run do
  if m≤2 then return .word 0
  if m=3 then return .append (.word 0) (.word 1)
  let rs := List.range (m+1)
  let asc := (rs.filter (fun r => 5≤r && r%4=1)).map (delta m)
  let desc := ((rs.filter (fun r => 3≤r && r%4=3)).reverse).map (delta m)
  let center := if m%4=0 then [.word 1,.word 0] else [.word 0]
  return parts (asc ++ center ++ desc)

/-- Build one dynamic-programming row per width; the final concatenation is
W_(n+1) = 1 W_n followed by Z_(n+1), as in Theorem 4. -/
structure State (α : Type) where
  z : Nat → α
  w : α

def build {α} (emptyWord : α)
    (eval : (Nat → α) → α → Expr → α) : Nat → State α
  | 0 => ⟨fun _ => emptyWord,emptyWord⟩
  | n+1 =>
    let prev := build emptyWord eval n
    let zn := eval prev.z prev.w (zeroRule (n+1))
    let tbl := fun k => if k=n+1 then zn else prev.z k
    ⟨tbl,eval tbl prev.w (.append (.prepend (2^n) .previousW) (.previousZ (n+1)))⟩

def literalState := build ([0] : List Int) (fun z w e => e.literal z w)
def compiledState := build (singleton 0) (fun z w e => e.compile z w)

theorem stages_correct (n : Nat) :
    (∀ k,flatten ((compiledState n).z k)=observe ((literalState n).z k)) ∧
      flatten (compiledState n).w=observe (literalState n).w := by
  induction n with
  | zero => exact ⟨fun _ => rfl,rfl⟩
  | succ n ih =>
    obtain ⟨hz,hw⟩ := ih
    let q := zeroRule (n+1)
    have hq := q.correct hz hw
    have ht (k : Nat) : flatten (if k=n+1 then q.compile (compiledState n).z (compiledState n).w
        else (compiledState n).z k) =
        observe (if k=n+1 then q.literal (literalState n).z (literalState n).w
        else (literalState n).z k) := by
      by_cases h : k=n+1
      · simpa only [h,if_true] using hq
      · simpa only [h,if_false] using hz k
    refine ⟨ht,?_⟩
    exact (Expr.append (.prepend (2^n) .previousW) (.previousZ (n+1))).correct ht hw

theorem published_order (n : Nat) :
    flatten (compiledState n).w=observe (literalState n).w := (stages_correct n).2

end OneGray
