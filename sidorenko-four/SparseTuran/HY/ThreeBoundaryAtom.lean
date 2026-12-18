import SparseTuran.HY.ThreeBlock
import SparseTuran.HY.ThreePairs

namespace SparseTuran.HY
variable {V : Type*} [DecidableEq V]

/-- Henning–Yeo Claim 7. Any embedded bad graph with three neighbours in a
minimal failure of the mixed inequality is the two-vertex atom. -/
theorem MinimalFailure.atom_of_three_boundary {H R : Hypergraph V} (m : MinimalFailure H)
    (bad : Bad R) (inside : R.edges ⊆ H.edges) (three : (boundary H R.edges).card=3) : Atom R :=
  m.atom_of_three_boundary_of_flex bad inside three bad.threePairFlex

end SparseTuran.HY
