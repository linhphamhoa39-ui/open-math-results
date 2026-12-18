import FibRun.Encoding

namespace FibRun

private theorem head_coordinate (b : Bool) (xs : List Bool) :
    (if b then 0 else 1) ∈ encode (b :: xs) := by
  rw [encode, mem_shift]
  exact ⟨le_rfl, by simpa using first_mem (b := b) (len := 1) (i := 0) (by decide) xs⟩

private theorem opposite_heads (xs : List Bool) (hlen : 2 ≤ xs.length) :
    ∃ i, i ∈ encode (false :: xs) ∧ i ∈ encode (true :: xs) := by
  cases xs with
  | nil => simp at hlen
  | cons a xs =>
    cases xs with
    | nil => simp at hlen
    | cons c rest =>
      cases a with
      | true =>
        refine ⟨1, head_coordinate false _, ?_⟩
        simpa [encode, runsFrom] using first_mem (b := true) (len := 2) (i := 1) (by decide) (c :: rest)
      | false =>
        cases c with
        | false =>
          refine ⟨3, ?_, ?_⟩
          · simp only [encode, Bool.false_eq_true, if_false, mem_shift, runsFrom, if_pos rfl]
            exact ⟨by decide, first_mem (b := false) (len := 3) (i := 2) (by decide) rest⟩
          · simp only [encode, if_true, shift_zero, runsFrom]
            apply mem_block.mpr
            exact Or.inr ⟨by decide, first_mem (b := false) (len := 2) (i := 0) (by decide) rest⟩
        | true =>
          refine ⟨6, ?_, ?_⟩
          · simp only [encode, Bool.false_eq_true, if_false, mem_shift, runsFrom, if_pos rfl,
              Bool.true_eq_false]
            refine ⟨by decide, mem_block.mpr (Or.inr ⟨by decide, ?_⟩)⟩
            exact first_mem (b := true) (len := 1) (i := 0) (by decide) rest
          · simp only [encode, if_true, shift_zero, runsFrom, Bool.false_eq_true,
              Bool.true_eq_false, if_false]
            apply mem_block.mpr
            apply Or.inr
            refine ⟨by decide, mem_block.mpr (Or.inr ⟨by decide, ?_⟩)⟩
            exact first_mem (b := true) (len := 1) (i := 0) (by decide) rest

theorem adjacent_share {u v : List Bool} (h : AdjIn u v) (hn : 3 ≤ u.length) :
    ∃ i, i ∈ encode u ∧ i ∈ encode v := by
  cases h with
  | head b xs =>
    have hlen : 2 ≤ xs.length := by simpa using hn
    obtain ⟨i, h0, h1⟩ := opposite_heads xs hlen
    cases b
    · exact ⟨i, h0, h1⟩
    · exact ⟨i, h1, h0⟩
  | tail b _ => exact ⟨_, head_coordinate b _, head_coordinate b _⟩

end FibRun
