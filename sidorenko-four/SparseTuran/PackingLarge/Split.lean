import SparseTuran.PackingLarge.Labels
import SparseTuran.PackingLarge.KernelBV

namespace SparseTuran.PackingLarge

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option bvs4.chunk 250
set_option bvs4.chunkHints 2400

def demands : List Demand := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

/-- Split a demand between two blocks. Each label is assigned to one side. -/
theorem good_split (x y : Counts) (s : Demand)
    (hx : atMostThree x = true) (hy : atMostThree y = true)
    (h : good (x.zip (·+·) y) s = true) :
    ∃ t : Demand, good x (s &&& t) = true ∧ good y (s &&& ~~~t) = true := by
  suffices hs : demands.any (fun t => good x (s &&& t) && good y (s &&& ~~~t)) = true by
    obtain ⟨t,_,ht⟩ := List.any_eq_true.mp hs
    exact ⟨t, (by simpa using ht)⟩
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,i⟩
  have cases_s : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 := by
    exact (by decide : ∀ u : Demand, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨ u = 15) s
  rcases cases_s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [demands, List.any_cons, List.any_nil, Bool.or_false, atMostThree, Four.zip,
    good, one, two, three] at *
  all_goals kernel_bv

end SparseTuran.PackingLarge
