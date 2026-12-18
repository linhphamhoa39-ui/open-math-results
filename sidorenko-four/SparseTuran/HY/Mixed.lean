import SparseTuran.HY.Endgame
import SparseTuran.HY.PairEnd.Finish
import SparseTuran.HY.ThreeBoundaryAtom
import SparseTuran.Reduction.Shrink

namespace SparseTuran.HY

/-- Henning and Yeo's mixed transversal bound for finite simple
hypergraphs, including the exceptional-component correction. -/
theorem mixed_bound (V : Type*) [DecidableEq V] : MixedBound V := by
  intro H sub sizes
  apply bound_of_no_minimal _ ⟨sizes,sub⟩
  intro J fail
  have atoms : ThreeAtoms J := fun _ => fail.atom_of_three_boundary
  apply fail.endgame atoms
  intro e he two
  obtain ⟨s⟩ := PairEnd.of_two_edge fail atoms he two
  exact s.impossible fail

end SparseTuran.HY
