import FibRun.IrregularPieces

namespace FibRun.IrregularSeries
noncomputable section

local notation "x" => (PowerSeries.X : PS)

private theorem run_cleared :
    ((1-x)*(1-x^2))*(coreG.series*natG.series)=x^3 := by
  rw [coreG_spec]
  calc
    _ = x^3*((1-x)*natG.series)*((1-x^2)*evenG.series) := by ring
    _ = _ := by rw [natG_spec,evenG_spec]; ring

theorem list_cleared : (1-x-x^2)*listG.series=(1-x)*(1-x^2) := by
  have h := listG_spec
  have small := run_cleared
  linear_combination ((1-x)*(1-x^2))*h + listG.series*small

theorem flank_zero_cleared :
    (1-x-x^2)*(listG.series*coreG.series)=x^3*(1-x) := by
  calc
    _ = ((1-x-x^2)*listG.series)*coreG.series := by ring
    _ = _ := by
      rw [list_cleared,coreG_spec]
      linear_combination (1-x)*x^3*evenG_spec

theorem flank_pos_cleared :
    (1-x-x^2)*(listG.series*coreG.series*(x*natG.series))=x^4 := by
  calc
    _ = ((1-x-x^2)*(listG.series*coreG.series))*(x*natG.series) := by ring
    _ = _ := by
      rw [flank_zero_cleared]
      linear_combination x^4*natG_spec

end
end FibRun.IrregularSeries
