import FibRun.Semantics
import Mathlib.Data.Finset.Card

namespace FibRun.RunCount

/-- Unrestricted, reading a run of `n+1` ones, or awaiting `n+1` mandatory zeros. -/
inductive State where
  | free
  | ones (n : ℕ)
  | zeros (n : ℕ)
  deriving DecidableEq

def step : State → Bool → Option State
  | .free, false | .zeros 0, false => some .free
  | .free, true => some (.ones 0)
  | .ones n, true => some (.ones (n+1))
  | .ones n, false => some (.zeros n)
  | .zeros (n+1), false => some (.zeros n)
  | .zeros _, true => none

def accepts : State → List Bool → Bool
  | s, [] => s == .free
  | s, b::w => match step s b with
    | none => false
    | some a => accepts a w

def valid (w : List Bool) := accepts .free (w ++ [false,false])

def flips : List Bool → List (List Bool)
  | [] => []
  | b::w => ((!b)::w)::((flips w).map (b::·))

def degree (w : List Bool) : ℕ := (flips w).countP valid

/-- In the truth table for `n` suffix bits, row `i` is the word whose binary index is `i`. -/
def index : List Bool → ℕ
  | [] => 0
  | false::w => index w
  | true::w => 2^w.length + index w

def pack (width low high : ℕ) := (low % (1 <<< width)) ||| (high <<< width)

structure Tables where
  vertices : ℕ
  one : ℕ
  two : ℕ
  three : ℕ

def empty : Tables := ⟨0,0,0,0⟩

def combine (width : ℕ) (l r : Tables) : Tables :=
  ⟨pack width l.vertices r.vertices,
   pack width (l.one ||| r.vertices) (r.one ||| l.vertices),
   pack width (l.two ||| (l.one &&& r.vertices)) (r.two ||| (r.one &&& l.vertices)),
   pack width (l.three ||| (l.two &&& r.vertices)) (r.three ||| (r.two &&& l.vertices))⟩

def table : ℕ → Option State → Tables
  | _, none => empty
  | 0, some s => ⟨if accepts s [false,false] then 1 else 0, 0, 0, 0⟩
  | n+1, some s => combine (2^n) (table n (step s false)) (table n (step s true))

def degreeTwoMask (m : ℕ) : ℕ :=
  let t := table m (some .free)
  t.vertices &&& (t.two ^^^ t.three)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem masks : degreeTwoMask 13 = (1 <<< 8128) ||| (1 <<< 2016) ∧
    degreeTwoMask 15 = (1 <<< 32640) ||| (1 <<< 8128) ∧
    degreeTwoMask 17 = (1 <<< 130816) ||| (1 <<< 32640) ∧
    degreeTwoMask 19 = (1 <<< 523776) ||| (1 <<< 130816) := by decide

end FibRun.RunCount
