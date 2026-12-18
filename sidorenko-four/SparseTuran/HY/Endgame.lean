import SparseTuran.HY.Middle.Linearize
import SparseTuran.HY.Middle.MixedOverlap
import SparseTuran.HY.Terminal.Closure
import SparseTuran.HY.PairEnd.Extract

namespace SparseTuran.HY
open Finset

variable {V : Type*} [DecidableEq V] {H : Hypergraph V}

/-- Once two-edges have been excluded, every exceptional copy has four
boundary edges. This first yields linearity and then the final contradiction. -/
theorem MinimalFailure.endgame (fail : MinimalFailure H) (atoms : ThreeAtoms H)
    (noPairs : ∀ e ∈ H.edges, e.card ≠ 2) : False := by
  have sizes : Terminal.LegalSizes H := by
    intro e he
    have range := fail.admissible.edge_size e he
    have ne := noPairs e he
    omega
  have four : FourBoundary H := by
    intro F emb
    have lower := fail.three_of_embedded F emb
    by_contra! small
    obtain ⟨sub,B,bad,rfl,_⟩ := emb
    obtain ⟨e,two,_,only⟩ := atoms B bad sub (by omega)
    exact noPairs e (sub (only ▸ mem_singleton_self _)) two
  exact Terminal.contradiction fail
    (fail.linear_of_boundary sizes four (fail.no_embedded four noPairs) (fail.mixed_intersection four)) sizes

end SparseTuran.HY
