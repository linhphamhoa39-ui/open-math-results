import FibRun.IrregularKeys
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace FibRun.IrregularRational

open IrregularSeries

variable {R : Type*} [CommRing R]

/-- Numerators of the three classes of the left and right contexts. -/
def sideNum (t : R) : Fin 3 → R
  | 0 => 1-t-t^2
  | 1 => t^3*(1-t)
  | 2 => t^4

def gapNum (t : R) : Fin 3 → R
  | 0 => 1-t
  | 1 => t*(1-t)
  | 2 => t^2

def tagNum (t : R) : Fin 5 → R
  | 0 => t*(1-t^2)
  | 1 | 2 => t^3*(1-t^2)
  | 3 | 4 => t^5

/-- Numerator for the binomial moment of the marked-edge degree difference. -/
def moment (t : R) (m : Fin 4) : R :=
  ∑ l : Fin 3, ∑ p : Fin 3, ∑ e : Fin 3, ∑ q : Fin 5, ∑ r : Fin 3,
    sideNum t l * gapNum t p * gapNum t e * tagNum t q * sideNum t r *
      ((scoreKey (l,p,e,q,r)).choose m.val : R)

/-- Moment numerators over the common denominator `(1-t²)(1-t-t²)²`. -/
def top (t : R) : Fin 4 → R
  | 0 => (1-t^2)*t*(1-t^4)
  | 1 => (1-t^2)*(2*t^2)*(1+2*t^3-t^4)
  | 2 => t^3*(1+5*t^3-3*t^4-7*t^5+9*t^6+2*t^7-5*t^8)
  | 3 => t^6*(1+t-2*t^2+3*t^4-2*t^6+t^7)

/- Finite integer coefficient lists, in ascending order. Evaluation commutes
with all arithmetic used here, so the checked coefficient lists work over any
commutative ring, including rings of formal power series. -/
private abbrev Coeffs := List ℤ

private def value (t : R) : Coeffs → R
  | [] => 0
  | a::as => (a : R) + t * value t as

private def plus : Coeffs → Coeffs → Coeffs
  | [], b => b
  | a, [] => a
  | a::as,b::bs => (a+b)::plus as bs

private def times (k : ℤ) (a : Coeffs) := a.map (k*·)

private def conv : Coeffs → Coeffs → Coeffs
  | [],_ => []
  | a::as,b => plus (times a b) (0 :: conv as b)

private def sumCoeffs : (n : ℕ) → (Fin n → Coeffs) → Coeffs
  | 0,_ => []
  | n+1,f => plus (f 0) (sumCoeffs n (fun i => f i.succ))

private def trim : Coeffs → Coeffs
  | [] => []
  | a::as =>
    let rest := trim as
    if a=0 ∧ rest=[] then [] else a::rest

private theorem value_plus (t : R) (a b : Coeffs) :
    value t (plus a b) = value t a + value t b := by
  induction a generalizing b with
  | nil => simp [plus,value]
  | cons x xs ih => cases b <;> simp [plus,value,ih]; ring

private theorem value_times (t : R) (k : ℤ) (a : Coeffs) :
    value t (times k a) = (k : R) * value t a := by
  induction a with
  | nil => simp [times,value]
  | cons x xs ih =>
    change ((k*x : ℤ):R) + t*value t (times k xs) = _
    rw [ih]
    simp [value]
    ring

private theorem value_conv (t : R) (a b : Coeffs) :
    value t (conv a b) = value t a * value t b := by
  induction a with
  | nil => simp [conv,value]
  | cons x xs ih => rw [conv,value_plus,value_times]; simp [value,ih]; ring

private theorem value_sum (t : R) (n : ℕ) (f : Fin n → Coeffs) :
    value t (sumCoeffs n f) = ∑ i : Fin n, value t (f i) := by
  induction n with
  | zero => simp [sumCoeffs,value]
  | succ n ih => rw [sumCoeffs,value_plus,ih,Fin.sum_univ_succ]

private theorem value_trim (t : R) (a : Coeffs) : value t (trim a) = value t a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x=0 ∧ trim xs=[]
    · rw [show trim (x::xs)=[] by simp [trim,h]]
      simp only [value,h.1,Int.cast_zero,zero_add]
      rw [←ih,h.2]; simp [value]
    · simpa [trim,h,value] using congrArg (fun z : R => (x : R)+t*z) ih

private def sideCoeffs : Fin 3 → Coeffs
  | 0 => [1,-1,-1]
  | 1 => [0,0,0,1,-1]
  | 2 => [0,0,0,0,1]

private def gapCoeffs : Fin 3 → Coeffs
  | 0 => [1,-1]
  | 1 => [0,1,-1]
  | 2 => [0,0,1]

private def tagCoeffs : Fin 5 → Coeffs
  | 0 => [0,1,0,-1]
  | 1 | 2 => [0,0,0,1,0,-1]
  | 3 | 4 => [0,0,0,0,0,1]

private theorem side_correct (t : R) (i : Fin 3) : value t (sideCoeffs i) = sideNum t i := by
  fin_cases i <;> simp [sideCoeffs,sideNum,value] <;> ring

private theorem gap_correct (t : R) (i : Fin 3) : value t (gapCoeffs i) = gapNum t i := by
  fin_cases i <;> simp [gapCoeffs,gapNum,value] <;> ring

private theorem tag_correct (t : R) (i : Fin 5) : value t (tagCoeffs i) = tagNum t i := by
  fin_cases i <;> simp [tagCoeffs,tagNum,value] <;> ring

private def momentCoeffs (m : Fin 4) :=
  sumCoeffs 3 fun l => sumCoeffs 3 fun p => sumCoeffs 3 fun e =>
  sumCoeffs 5 fun q => sumCoeffs 3 fun r =>
    times ((scoreKey (l,p,e,q,r)).choose m.val)
      (conv (conv (conv (conv (sideCoeffs l) (gapCoeffs p)) (gapCoeffs e)) (tagCoeffs q)) (sideCoeffs r))

private theorem moment_correct (t : R) (m : Fin 4) : value t (momentCoeffs m) = moment t m := by
  simp only [moment,momentCoeffs,value_sum,value_times,value_conv,side_correct,gap_correct,tag_correct,Int.cast_natCast]
  simp only [mul_comm (↑(Nat.choose _ _) : R)]

private def checkedCoeffs : Fin 4 → Coeffs
  | 0 => [0,1,-2,0,2,-2,2,0,-2,1]
  | 1 => [0,0,2,-4,0,8,-12,4,8,-8,2]
  | 2 => [0,0,0,1,-2,1,5,-13,4,20,-23,0,12,-5]
  | 3 => [0,0,0,0,0,0,1,-1,-3,5,1,-6,1,5,-4,1]

private theorem checked_correct (t : R) (m : Fin 4) :
    value t (checkedCoeffs m) = (1-t)^2 * top t m := by
  fin_cases m <;> simp [checkedCoeffs,value,top] <;> ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem certificate (m : Fin 4) : trim (momentCoeffs m) = checkedCoeffs m := by
  fin_cases m <;> decide

theorem moment_eq (t : R) (m : Fin 4) : moment t m = (1-t)^2 * top t m := by
  rw [←moment_correct,←value_trim,certificate,checked_correct]

end FibRun.IrregularRational
