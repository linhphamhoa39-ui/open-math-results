import FibRun.IrregularSeries
import FibRun.IrregularFactors
import FibRun.IrregularRational
import FibRun.IrregularBridge
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

namespace FibRun.IrregularSeries
open IrregularRational
noncomputable section

local notation "x" => (PowerSeries.X : PS)

private theorem left_num (i : Fin 3) : (1-x-x^2)*(LeftG i).series=sideNum x i := by
  fin_cases i
  · change _ * (Gr.atom 0).series = _
    simp [Gr.series_atom,sideNum]
  · change _ * (listG.prod coreG).series = _
    simpa [Gr.series_prod,sideNum] using flank_zero_cleared
  · change _ * ((listG.prod coreG).prod (natG.shift 1)).series = _
    simpa [Gr.series_prod,Gr.series_shift,sideNum] using flank_pos_cleared

private theorem right_num (i : Fin 3) : (1-x-x^2)*(RightG i).series=sideNum x i := by
  fin_cases i
  · change _ * (Gr.atom 0).series = _
    simp [Gr.series_atom,sideNum]
  · change _ * (coreG.prod listG).series = _
    simpa [Gr.series_prod,sideNum,mul_comm] using flank_zero_cleared
  · change _ * ((coreG.prod (natG.shift 1)).prod listG).series = _
    simpa [Gr.series_prod,Gr.series_shift,sideNum,mul_comm,mul_left_comm,mul_assoc] using flank_pos_cleared

private theorem gap_num (i : Fin 3) : (1-x)*(GapG i).series=gapNum x i := by
  fin_cases i
  · change _ * (Gr.atom 0).series = _
    simp [Gr.series_atom,gapNum]
  · change _ * (Gr.atom 1).series = _
    simp [Gr.series_atom,gapNum,mul_comm]
  · change _ * (natG.shift 2).series = _
    simp only [Gr.series_shift,gapNum]
    linear_combination x^2*natG_spec

private theorem tag_num (i : Fin 5) : (1-x^2)*(TagG i).series=tagNum x i := by
  fin_cases i
  · change _ * (Gr.atom 1).series = _
    simp [Gr.series_atom,tagNum,mul_comm]
  · change _ * (Gr.atom 3).series = _
    simp [Gr.series_atom,tagNum,mul_comm]
  · change _ * (Gr.atom 3).series = _
    simp [Gr.series_atom,tagNum,mul_comm]
  all_goals
    change _ * (evenG.shift 5).series = _
    simp only [Gr.series_shift,tagNum]
    linear_combination x^5*evenG_spec

private theorem key_cleared (k : Key) :
    ((1-x)^2*(1-x^2)*(1-x-x^2)^2)*(bucket k).series=
      sideNum x k.1 * gapNum x k.2.1 * gapNum x k.2.2.1 * tagNum x k.2.2.2.1 * sideNum x k.2.2.2.2 := by
  obtain ⟨l,p,e,q,r⟩ := k
  change _ * ((LeftG l).prod ((GapG p).prod ((GapG e).prod ((TagG q).prod (RightG r))))).series = _
  simp only [Gr.series_prod]
  rw [←left_num,←gap_num,←gap_num,←tag_num,←right_num]
  ring

theorem moments_cleared (j : Fin 4) :
    ((1-x)^2*(1-x^2)*(1-x-x^2)^2)*momentGF j=moment x j := by
  rw [moment_buckets,Finset.mul_sum]
  simp only [←mul_assoc,key_cleared]
  simp only [moment,Key,Fintype.sum_prod_type]

/-- All four binomial-moment generating series, with the common denominator
of constant coefficient one. Coefficients on the left count actual edges of the graph. -/
theorem moments_rational (j : Fin 4) :
    ((1-x^2)*(1-x-x^2)^2)*momentGF j=top x j := by
  have h := (moments_cleared j).trans (moment_eq x j)
  have hi : (1-x : PS) ≠ 0 := by
    intro hz
    have hh := congrArg (PowerSeries.constantCoeff ℚ) hz
    simp at hh
  apply mul_left_cancel₀ (pow_ne_zero 2 hi)
  calc
    _ = ((1-x)^2*(1-x^2)*(1-x-x^2)^2)*momentGF j := by ring
    _ = _ := h

@[simp] theorem coeff_GF_edges (d n : ℕ) :
    PowerSeries.coeff ℚ n (GF d)=(Nat.card (Edge n d) : ℚ) := by
  rw [coeff_GF,edge_mark_card]

theorem coeff_moment_edges (j : Fin 4) (n : ℕ) :
    PowerSeries.coeff ℚ n (momentGF j) =
      ∑ d : Fin 4, (d.val.choose j.val : ℚ)*(Nat.card (Edge n d.val) : ℚ) := by
  simp only [momentGF,map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [←map_natCast (PowerSeries.C ℚ),PowerSeries.coeff_C_mul,coeff_GF_edges]

end
end FibRun.IrregularSeries
