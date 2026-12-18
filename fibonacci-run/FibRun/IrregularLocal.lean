import FibRun.IrregularDegree

namespace FibRun.IrregularDegree

abbrev Run := ℕ × ℕ

def lastGap (p : ℕ) : List Run → ℕ
  | [] => p
  | (_,e)::rs => lastGap e rs

theorem runScore_append (p : ℕ) (xs ys : List Run) :
    runScore p (xs++ys) = runScore p xs + runScore (lastGap p xs) ys := by
  induction xs generalizing p with
  | nil => simp [runScore,lastGap]
  | cons x xs ih => obtain ⟨k,e⟩ := x; simp [runScore,lastGap,ih,Nat.add_assoc]

def bond (u v : ℕ) := if 0<u ∧ 0<v then 1 else 0

def nextGap : List Run → ℕ
  | [] => 0
  | (_,e)::_ => e

private theorem tailScore (p : ℕ) (rs : List Run) :
    runScore p rs = runScore 0 rs + bond p (nextGap rs) := by
  cases rs with
  | nil => simp [runScore,bond,nextGap]
  | cons r rs => obtain ⟨k,e⟩ := r; simp [runScore,bond,nextGap]; omega

/-- A movable gap is either at the start or immediately follows a run. -/
inductive Left where
  | initial
  | later (start : ℕ) (previous : List Run) (run : ℕ)

def Left.whole (c : Left) (gap : ℕ) (rest : List Run) : ℕ × List Run :=
  match c with
  | .initial => (gap,rest)
  | .later p previous k => (p,previous ++ (k,gap)::rest)

def Left.scoreAt (c : Left) (p : ℕ) (rs : List Run) :=
  let a := c.whole p rs
  score a.1 a.2

def Left.before (c : Left) : Option ℕ :=
  match c with
  | .initial => none
  | .later p xs _ => some (lastGap p xs)

private def Left.fixed : Left → ℕ
  | .initial => 0
  | .later p xs k => (p-2) + runScore p xs + min (k+1) 2

def leftCost : Option ℕ → ℕ → ℕ
  | none,p => p-2
  | some l,p => (p-1) + bond l p

private theorem decompose (c : Left) (p : ℕ) (rs : List Run) :
    c.scoreAt p rs = c.fixed + leftCost c.before p + runScore p rs := by
  cases c with
  | initial => simp [Left.scoreAt,Left.whole,Left.fixed,Left.before,leftCost,score]
  | later s xs k =>
    simp [Left.scoreAt,Left.whole,Left.fixed,Left.before,score,runScore_append,runScore,leftCost,bond]
    omega

def localScore (l : Option ℕ) (r p e a : ℕ) :=
  leftCost l p + (e-1) + bond p e + bond e r + min a 2

private theorem marked (c : Left) (r : List Run) (p k e : ℕ) :
    c.scoreAt p ((k,e)::r) = (c.fixed + runScore 0 r) +
      localScore c.before (nextGap r) p e (k+1) := by
  rw [decompose,runScore,tailScore e r]
  simp only [localScore,bond]
  omega

/-- The change of total degree under left, right, or singleton deletion. -/
inductive End where | single | first | last deriving DecidableEq, Repr

def delta (which : End) (l : Option ℕ) (r p e k : ℕ) : ℕ :=
  match which with
  | .single => leftCost l (p+3+e) + bond (p+3+e) r - localScore l r p e 1
  | .first => localScore l r (p+1) (e+1) (k+1) - localScore l r p e (k+2)
  | .last => localScore l r p (e+2) (k+1) - localScore l r p e (k+2)

set_option maxHeartbeats 2000000 in
private theorem localBounds (which : End) (l : Option ℕ) (r p e k : ℕ) :
    let (src,tgt) := match which with
      | .single => (localScore l r p e 1, leftCost l (p+3+e) + bond (p+3+e) r)
      | .first => (localScore l r p e (k+2), localScore l r (p+1) (e+1) (k+1))
      | .last => (localScore l r p e (k+2), localScore l r p (e+2) (k+1))
    src ≤ tgt ∧ tgt ≤ src+3 := by
  cases l with
  | none =>
    by_cases hp : 0<p <;> by_cases he : 0<e <;> by_cases hr : 0<r <;>
      cases which <;> simp [localScore,leftCost,bond, Nat.min_def, *] <;> (try split_ifs) <;> omega
  | some l =>
    by_cases hl : 0<l <;> by_cases hp : 0<p <;> by_cases he : 0<e <;> by_cases hr : 0<r <;>
      cases which <;> simp [localScore,leftCost,bond, Nat.min_def, *] <;> (try split_ifs) <;> omega

theorem delta_le_three (side : End) (l : Option ℕ) (r p e k : ℕ) : delta side l r p e k ≤ 3 := by
  have h := localBounds side l r p e k
  cases side <;> simp only [delta] at * <;> omega

theorem single_score (c : Left) (p e : ℕ) (r : List Run) :
    c.scoreAt (p+3+e) r = c.scoreAt p ((0,e)::r) + delta .single c.before (nextGap r) p e 0 := by
  rw [marked,decompose,tailScore (p+3+e)]
  have h := (localBounds .single c.before (nextGap r) p e 0).1
  simp only [Nat.zero_add]
  simp only [delta] at *
  omega

theorem first_score (c : Left) (p e k : ℕ) (r : List Run) :
    c.scoreAt (p+1) ((k,e+1)::r) = c.scoreAt p ((k+1,e)::r) +
      delta .first c.before (nextGap r) p e k := by
  rw [marked,marked]
  have h := (localBounds .first c.before (nextGap r) p e k).1
  rw [show k+1+1=k+2 by omega]
  simp only [delta] at *
  omega

theorem last_score (c : Left) (p e k : ℕ) (r : List Run) :
    c.scoreAt p ((k,e+2)::r) = c.scoreAt p ((k+1,e)::r) +
      delta .last c.before (nextGap r) p e k := by
  rw [marked,marked]
  have h := (localBounds .last c.before (nextGap r) p e k).1
  rw [show k+1+1=k+2 by omega]
  simp only [delta] at *
  omega

end FibRun.IrregularDegree
