import SparseTuran.FromMixed
import SparseTuran.HY.Mixed

namespace SparseTuran

/-- Sidorenko's exceptional four-uniform Turán family (Section 8). -/
theorem sidorenko (m : ℕ) (hm : 0 < m) :
    turan (7*m+3) (4*m+3) = 7*m+3 :=
  sidorenko_of_mixed m hm (HY.mixed_bound _)

end SparseTuran
