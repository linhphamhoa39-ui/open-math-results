import QUniform.SmallSlopes
import QUniform.Tracks.Theorem
import QUniform.Buffer.Finish

namespace QUniform

/-- A spanning path in the one-bit graph of the unrestricted word family. -/
theorem gray_all (q n : ℕ) (hq : 0 < q) : GrayPath (Words q (.o n) n) := by
  by_cases small : q ≤ 2
  · exact small_slopes hq small n
  by_cases large : 5 ≤ q
  · exact Buffer.five_up large n
  exact Tracks.path q (by omega) n

/-- The number of differing coordinates of two words of the same length. -/
abbrev hamming (u v : Word) : ℕ := QGray.Language.hamming u v

/-- Baril–Kirgizov–Vajnovszki, Conjecture 1 (2022). The language here is
defined directly by maximal runs. The list has no repetitions, contains
exactly the required words, and every transition changes one coordinate. -/
theorem bkv_conjecture_one (q n : ℕ) (hq : 0 < q) :
    ∃ order : List Word, order.Nodup ∧
      (∀ w, w ∈ order ↔ w.length = n ∧ Original q w) ∧
      order.Chain' (fun u v => hamming u v = 1) := by
  obtain ⟨order, perm, chain⟩ := gray_all q n hq
  refine ⟨order, perm.nodup_iff.mpr (words_nodup ..),
    fun w => perm.mem_iff.trans (unrestricted_mem q hq n w), ?_⟩
  exact chain.imp fun u v e =>
    ((QGray.Language.adj_iff_hamming u v).mp ((edge_two_iff u v).mpr e)).2

end QUniform
