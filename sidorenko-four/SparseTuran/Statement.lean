import SparseTuran.Upper
import SparseTuran.Transversal

namespace SparseTuran

/-- A proof of the transversal formulation resolves exactly the published question. -/
theorem sidorenko_iff (m : ℕ) (hm : 0 < m) :
    turan (7*m+3) (4*m+3) = 7*m+3 ↔ TransversalTarget m := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  obtain ⟨B⟩ := construction r
  apply exact_iff_target
  rw [show 7*(r+1)+3 = 10+7*r by omega, show 4*(r+1)+2 = 6+4*r by omega]
  exact B

end SparseTuran
