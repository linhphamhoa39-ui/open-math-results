import ResetThreshold.PathLabel
import Mathlib.Tactic.Linarith

namespace ResetThreshold.Path

/-- All consecutive phases in this interval are present on the upper arm. -/
private theorem upper_phase {j k : ℤ} (hk : 2≤k) {b : ℤ}
    (hlo : -((j+2*k)/2)≤b) (hhi : b < -((j+2*k)/2)+rankCycle j k) :
    ∃ d, 1≤d ∧ d≤j+2*k ∧ phase k d=b := by
  unfold rankCycle at hhi
  by_cases hb : b<0
  · refine ⟨-2*b,by omega,by omega,?_⟩; unfold phase; split_ifs <;> omega
  · refine ⟨2*(b+k-1)+1,by omega,by omega,?_⟩; unfold phase; split_ifs <;> omega

theorem grid_covered {j k t u v : ℤ} (hj : 2≤j) (hk : 2≤k)
    (hu : u*delta k t = 1+rankCycle j k*v) (m : ℤ) :
    ∃ i z, Valid j k t i ∧ label k t u i=spacing t*m+circumference j k t*z := by
  let lo := -((j+2*k)/2)
  let L := rankCycle j k
  let a := delta k t*m-lo
  let b := lo+a%L
  have hL : 0<L := by dsimp [L,rankCycle]; omega
  have hrem₀ := Int.emod_nonneg a (show L≠0 by omega)
  have hrem₁ := Int.emod_lt_of_pos a hL
  obtain ⟨d,hd₀,hd₁,hd⟩ := upper_phase hk (b:=b)
    (show lo≤b by dsimp [b]; omega) (show b<lo+L by dsimp [b]; omega)
  refine ⟨.upper d,v*m-u*(a/L),⟨hd₀,hd₁⟩,?_⟩
  have hrel : b+L*(a/L) = delta k t*m := by
    have h := Int.emod_add_ediv a L
    dsimp only [b,a] at *; omega
  change u*spacing t*phase k d+0=spacing t*m+L*spacing t*(v*m-u*(a/L))
  rw [hd]
  change u*delta k t = 1+L*v at hu
  linear_combination u*(spacing t)*hrel + (spacing t)*m*hu

end ResetThreshold.Path
