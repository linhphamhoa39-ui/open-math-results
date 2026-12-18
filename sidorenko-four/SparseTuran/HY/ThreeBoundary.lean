import SparseTuran.HY.SmallNeighbor
import SparseTuran.HY.LargeNeighbor

namespace SparseTuran.HY
open Finset
variable {V : Type*} [DecidableEq V]

/-- Henning–Yeo Claim 3. A bad subhypergraph of a minimal counterexample
has at least three outside edges meeting its vertices. -/
theorem MinimalFailure.three_boundary {H R : Hypergraph V} (m : MinimalFailure H)
    (bad : Bad R) (inside : R.edges ⊆ H.edges) : 3 ≤ (boundary H R.edges).card := by
  have two := m.two_boundary bad inside
  by_contra! low
  obtain ⟨s,t,e,f,_,_,h⟩ := m.frame_of_two_boundary bad inside (by omega)
  by_cases small : ((e ∪ f) \ {s,t}).card ≤ 4
  · exact h.small_impossible m small
  · exact h.large_impossible m (by omega)

theorem MinimalFailure.three_of_embedded {H : Hypergraph V} (m : MinimalFailure H)
    (F : Family V) (embedded : Embedded H F) : 3 ≤ (boundary H F).card := by
  obtain ⟨inside,R,bad,rfl,_⟩ := embedded
  exact m.three_boundary bad inside

end SparseTuran.HY
