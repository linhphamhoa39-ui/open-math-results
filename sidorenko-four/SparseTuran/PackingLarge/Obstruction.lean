import SparseTuran.PackingLarge.Bridge
import SparseTuran.PackingLarge.TriangleObstruction

namespace SparseTuran.PackingLarge

/-- In the one-core residual, a blocked center uses a single doubled triangle
and saturates all six points there. No other component meets any of its four rows. -/
theorem blocked_star (core : Four (BitVec 9)) {xs n} (tail : Packed xs n)
    (hc : capacity core 3 = true) (hs : atMostThree (counts core) = true)
    (bound : n = remainder (counts core))
    (bad : ¬ ∃ t ∈ coreTrans, Realizes xs (needed t core)) :
    isEmpty core ∧ ∃ pre x post, xs = pre ++ x :: post ∧ counts x = full ∧
      twice x = 63 ∧ ∀ y ∈ pre ++ post, isEmpty y := by
  have he : isEmpty core := by
    apply Classical.byContradiction
    intro h
    obtain ⟨t,ht,hr⟩ := List.any_eq_true.mp (core_bridge core hc hs h)
    rw [← bound] at hr
    exact bad ⟨t,ht,tail.realize hr⟩
  refine ⟨he,blocked_triangles tail ?_ ?_⟩
  · rw [bound]
    rcases core with ⟨a,b,c,d⟩
    simp only [counts, Four.map, wt, full, remainder, Four.mk.injEq, isEmpty] at *
    kernel_bv
  · intro hr
    refine bad ⟨37,by decide,?_⟩
    have hneeded : needed 37 core = 15 := by
      rcases core with ⟨a,b,c,d⟩
      simp only [isEmpty, needed] at *
      kernel_bv
    rwa [hneeded]

end SparseTuran.PackingLarge
