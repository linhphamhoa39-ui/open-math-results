import SparseTuran.Statement
import SparseTuran.SmallStructure.Result
import SparseTuran.PackingLarge.Branch

namespace SparseTuran
open Hypergraph

/-- Both sizes of a maximum star packing contradict a minimal counterexample. -/
theorem no_minimal_of_mixed {V : Type*} [DecidableEq V] (bh : HY.MixedBound V) (k : ℕ)
    (J : Hypergraph V) : ¬ Minimal k J := by
  intro w
  obtain ⟨C,max⟩ := J.maximum_exists
  have r := max.reduction bh w.toWitness
  rcases (reduction_tight bh w.toWitness r).alternatives with large|small
  · exact PackingLarge.eliminate bh w max large
  · exact SmallStructure.no_small_packing bh w max small

theorem sidorenko_of_mixed (m : ℕ) (hm : 0 < m) (bh : HY.MixedBound (Fin (7*m+3))) :
    turan (7*m+3) (4*m+3) = 7*m+3 :=
  (sidorenko_iff m hm).mpr (target_of_no_minimal m hm (no_minimal_of_mixed bh))

end SparseTuran
