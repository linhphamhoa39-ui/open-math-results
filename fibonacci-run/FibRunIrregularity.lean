import FibRun.IrregularEnumeration
import FibRun.IrregularInvariant
import Mathlib.RingTheory.PowerSeries.Inverse

namespace FibRun.IrregularSeries

open IrregularRational
noncomputable section

local notation "T" => (PowerSeries.X : PS)
local notation "Z" => (Polynomial.X : Polynomial ℚ)

/-- The four rational functions in the answer to Question 10.3,
expanded at zero using the unit-constant denominator. -/
def answerSeries (j : Fin 4) : PS := ((1-T^2)*(1-T-T^2)^2)⁻¹ * top T j

theorem moments_explicit (j : Fin 4) : momentGF j = answerSeries j := by
  rw [answerSeries,←moments_rational j,←mul_assoc,PowerSeries.inv_mul_cancel,one_mul]
  simp

/-- The full polynomial. Each edge contributes exactly one monomial whose
exponent is the absolute difference of its two literal graph degrees. -/
theorem irregularity_polynomial (n : ℕ) :
    graphPolynomial n = ∑ j : Fin 4,
      Polynomial.C (PowerSeries.coeff ℚ n (answerSeries j)) * (Z-1)^j.val := by
  rw [graphPolynomial,sumByMagnitude (fun i => Z^i)]
  simp_rw [←moments_explicit,coeff_moment_edges]
  simp [Fin.sum_univ_succ,Nat.choose,nsmul_eq_mul]
  ring

/-- The generating function for Albertson's scalar irregularity. -/
theorem irregularity_scalar (n : ℕ) :
    albertson n = PowerSeries.coeff ℚ n
      (((1-T-T^2)^2)⁻¹ * (2*T^2*(1+2*T^3-T^4))) := by
  have h := coeff_moment_edges (1 : Fin 4) n
  have hs : momentGF 1 = ((1-T-T^2)^2)⁻¹ * (2*T^2*(1+2*T^3-T^4)) := by
    have hr := moments_rational (1 : Fin 4)
    change (1-T^2)*(1-T-T^2)^2 * momentGF 1 = (1-T^2)*(2*T^2)*(1+2*T^3-T^4) at hr
    have unit : PowerSeries.constantCoeff ℚ (1-T^2) ≠ 0 := by simp
    have ne : (1-T^2 : PS) ≠ 0 := by intro he; simp [he] at unit
    have hc : (1-T-T^2)^2 * momentGF 1 = 2*T^2*(1+2*T^3-T^4) :=
      mul_left_cancel₀ ne (by simpa only [mul_assoc] using hr)
    rw [←hc,←mul_assoc,PowerSeries.inv_mul_cancel,one_mul]
    simp
  rw [←hs,h,albertson,sumByMagnitude (fun i => (i : ℚ))]
  simp [nsmul_eq_mul,mul_comm]

end
end FibRun.IrregularSeries
