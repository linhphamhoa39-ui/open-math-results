import QUniform.SlopeOne
import QUniform.SlopeTwo

namespace QUniform

/-- The original BKV slope-one construction and the slope-two two-bit construction
    cover the two smallest positive slopes in the common word graph. -/
theorem small_slopes {q : ℕ} (hq : 0 < q) (hsmall : q ≤ 2) (n : ℕ) :
    GrayPath (Words q (.o n) n) := by
  rcases (show q=1 ∨ q=2 by omega) with rfl|rfl
  · exact SlopeOne.full n
  · exact small_slope_two n

end QUniform
