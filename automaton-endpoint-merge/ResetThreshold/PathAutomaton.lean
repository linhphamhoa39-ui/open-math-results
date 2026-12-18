import Mathlib.Data.Int.Basic

namespace ResetThreshold.Path

/-- Zhang's two arms are indexed from the common junction. -/
inductive Node
  | upper (d : ℤ)
  | joint
  | lower (d : ℤ)
  deriving DecidableEq

def Valid (j k t : ℤ) : Node → Prop
  | .upper d => 1≤d ∧ d≤j+2*k
  | .joint => True
  | .lower d => 1≤d ∧ d<t

/-- Definition 2.1, with true for a, false for b, and both endpoint conventions. -/
def step (j k t : ℤ) (c : Bool) : Node → Node
  | .joint => if c then .lower 1 else .upper (2*k)
  | .upper d =>
    if c then
      if d%2=1 then (if d=1 then .joint else .upper (d-1))
      else .upper (min (d+1) (j+2*k))
    else if d%2=1 then .upper (min (d+1) (j+2*k)) else .upper (d-1)
  | .lower d =>
    if c then
      if d=1 then .upper (2*k-1)
      else if d%2=0 then .lower (min (d+1) (t-1)) else .lower (d-1)
    else if d%2=0 then .lower (d-1) else .lower (min (d+1) (t-1))

def run (j k t : ℤ) (w : List Bool) (i : Node) := w.foldl (fun q c => step j k t c q) i

def Resets (j k t : ℤ) (w : List Bool) := ∃ z, ∀ i, Valid j k t i → run j k t w i=z

theorem step_valid {j k t : ℤ} (hj : 2≤j) (hk : 2≤k) (ht : 2≤t)
    {i : Node} (hi : Valid j k t i) (c : Bool) : Valid j k t (step j k t c i) := by
  cases i <;> cases c <;> simp_all only [step,Valid,if_true,if_false,Bool.false_eq_true] <;>
    (try split_ifs) <;> (try simp only [Valid]) <;> first | trivial | constructor <;> omega

def rankCycle (j k : ℤ) := j+k+1
def delta (k t : ℤ) := t-k
def spacing (t : ℤ) := 4*t-2
def circumference (j k t : ℤ) := rankCycle j k*spacing t
def lowerBound (j k t : ℤ) := (2*t-1)*(j+k)

end ResetThreshold.Path
