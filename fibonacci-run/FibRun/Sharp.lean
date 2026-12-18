import FibRun.Overlap
import FibRun.Metric

namespace FibRun

private theorem length_alternating (b : Bool) (n : ℕ) : (alternating b n).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [alternating, ih]

private theorem alternate_runs (b : Bool) (q n : ℕ) :
    runsFrom b q (alternating (!b) n) = q :: List.replicate n 1 := by
  induction n generalizing b q with
  | zero => rfl
  | succ n ih =>
    cases b <;> simp [alternating, runsFrom, List.replicate_succ]
    · exact ih true 1
    · exact ih false 1

private theorem single_residue (n a : ℕ) (h : a ∈ blocks (List.replicate n 1)) :
    a % 3 = 0 := by
  induction n generalizing a with
  | zero => simp [blocks] at h
  | succ n ih =>
    rw [List.replicate_succ, blocks, mem_block] at h
    rcases h with h | ⟨ha,hb⟩
    · omega
    · have := ih _ hb
      omega

private theorem alternating_overlap (n : ℕ) :
    (encode (false :: true :: alternating false n) ∩
      encode (true :: true :: alternating false n)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  suffices ∀ j, j ∈ encode (false :: true :: alternating false n) →
      j ∈ encode (true :: true :: alternating false n) → j = 1 by
    exact (this a (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp ha).2).trans
      (this b (Finset.mem_inter.mp hb).1 (Finset.mem_inter.mp hb).2).symm
  intro j hj hk
  have hA : runsFrom false 1 (true :: alternating false n) =
      List.replicate (n+2) 1 := by
    simpa only [alternating, List.replicate_succ] using alternate_runs false 1 (n+1)
  have hB : runsFrom true 1 (true :: alternating false n) = 2 :: List.replicate n 1 := by
    simpa only [runsFrom, if_pos rfl] using alternate_runs true 2 n
  simp only [encode, Bool.false_eq_true, if_false, mem_shift, hA] at hj
  simp only [encode, if_true, shift_zero, hB, blocks, mem_block] at hk
  have hh := single_residue _ _ hj.2
  rcases hk with hlow | ⟨hhigh, hrest⟩
  · omega
  · have := single_residue _ _ hrest
    omega

theorem extremal_input (n : ℕ) (hn : 0 < n) :
    ∃ u v : List Bool, u.length = n ∧ v.length = n ∧ AdjIn u v ∧
      (if n ≤ 2 then 2*n else 2*n-2) ≤ ham (encode u) (encode v) := by
  rcases n with _ | n
  · omega
  rcases n with _ | n
  · exact ⟨[false], [true], rfl, rfl, .head false [], by decide⟩
  rcases n with _ | n
  · exact ⟨[false,false], [true,false], rfl, rfl, .head false [false], by decide⟩
  let xs := true :: alternating false (n+1)
  have hlen : xs.length = n+2 := by simp [xs, length_alternating]
  refine ⟨false :: xs, true :: xs, by simp [hlen], by simp [hlen], .head false _, ?_⟩
  have hi := alternating_overlap (n+1)
  have hc := ham_card (encode (false :: xs)) (encode (true :: xs))
  change (encode (false :: xs) ∩ encode (true :: xs)).card ≤ 1 at hi
  simp only [encode_card, List.length_cons, hlen] at hc
  rw [if_neg (by omega)]
  omega

end FibRun
