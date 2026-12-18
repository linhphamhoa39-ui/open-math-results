import SparseTuran.PackingLarge.Labels
import SparseTuran.PackingLarge.KernelBV

namespace SparseTuran.PackingLarge

set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option bvs4.chunk 250
set_option bvs4.chunkHints 2400

theorem triangle_good (x : Four (BitVec 6)) (s : Demand)
    (h : good (counts x) s = true) :
    triTrans.any (hits s x) = true := by
  rcases x with ⟨a,b,c,d⟩
  have cases_s : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 :=
    (by decide : ∀ u : Demand, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨ u = 15) s
  rcases cases_s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [List.any_nil, Bool.or_false,triTrans, List.any_cons, counts, Four.map, wt, hits, needed, good, one, two, three] at *
  all_goals kernel_bv

end SparseTuran.PackingLarge
