import QGray.Paths
import QGray.Language

namespace QGray
open Language

theorem visits_all (n : ℕ) : ∃ u v, Visits (wordsAt n) u v := by
  obtain ⟨k,rfl|rfl⟩ : ∃ k,n=2*k ∨ n=2*k+1 := ⟨n/2,by omega⟩
  · rw [wordsAt_even]
    exact even_path k
  · rw [wordsAt_odd]
    exact odd_path k

/-- Slope two in the 2022 Baril–Kirgizov–Vajnovszki conjecture, including
the empty word at width zero. The path enumerates exactly the words satisfying
the maximal zero-run/one-run condition and consecutive words differ in one bit. -/
theorem bkv_slope_two (n : ℕ) : ∃ ls : List Word, ls.Nodup ∧
    (∀ w, w∈ls ↔ w.length=n ∧ Original w) ∧
    ls.Chain' (fun u v => hamming u v=1) := by
  obtain ⟨_,_,p⟩ := visits_all n
  obtain ⟨ls,h,adj,_,_⟩ := p.exists_list
  exact ⟨ls,h.nodup_iff.mpr (wordsAt_nodup n),fun w=>h.mem_iff.trans (wordsAt_mem n w),
    adj.imp (fun u v e=>((adj_iff_hamming u v).mp e).2)⟩

end QGray
