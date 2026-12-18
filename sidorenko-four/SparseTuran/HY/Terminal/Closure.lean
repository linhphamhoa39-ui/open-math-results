import SparseTuran.HY.Terminal.Partners
import SparseTuran.HY.Terminal.Regular
import SparseTuran.HY.Middle.TwoDegree

namespace SparseTuran.HY.Terminal

variable {V : Type*} [DecidableEq V] {H : Hypergraph V}

/-- The complete terminal contradiction, following Claims 14–21 on the actual
minimal failure. Its two structural inputs are Claims 8 and 13. -/
theorem contradiction (fail : MinimalFailure H) (lin : Linear H) (sz : LegalSizes H) : False := by
  have only : TwoTriples H := fail.degree_two_triples lin sz
  have partner := claim18 fail lin sz only
  have reg := claim20 fail lin sz only partner
  exact terminal_impossible fail lin sz (claim21 fail lin sz (claim16 fail lin sz) reg)

end SparseTuran.HY.Terminal
