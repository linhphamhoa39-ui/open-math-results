import SparseTuran.Basic

namespace SparseTuran

private def fives : Finset (Finset (Fin 5)) := Finset.univ.powersetCard 4

private def fano : Finset (Finset (Fin 7)) :=
  {{0,1,2,4},{1,2,3,5},{2,3,4,6},{3,4,5,0},
   {4,5,6,1},{5,6,0,2},{6,0,1,3}}

private def pentad : Blocks (Fin 5) 5 3 where
  edges := fives
  size := by decide
  uniform := by decide
  bound := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def heptad : Blocks (Fin 7) 7 4 where
  edges := fano
  size := by decide
  uniform := by decide
  bound := by decide

/-- Two five-point complete four-graphs and r disjoint complements of Fano planes. -/
theorem construction (r : ℕ) : Nonempty (Blocks (Fin (10+7*r)) (10+7*r) (6+4*r)) := by
  induction r with
  | zero => exact ⟨(pentad.sum pentad).relabel finSumFinEquiv⟩
  | succ r ih =>
    obtain ⟨B⟩ := ih
    simpa [Nat.mul_succ, Nat.add_assoc] using
      (show Nonempty (Blocks (Fin ((10+7*r)+7)) ((10+7*r)+7) ((6+4*r)+4)) from
        ⟨(B.sum heptad).relabel finSumFinEquiv⟩)

theorem sidorenko_upper (m : ℕ) (hm : 1 ≤ m) : turan (7*m+3) (4*m+3) ≤ 7*m+3 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨B⟩ := construction r
  rw [show 7*(r+1)+3 = 10+7*r by omega]
  exact B.upper (by omega)

end SparseTuran
