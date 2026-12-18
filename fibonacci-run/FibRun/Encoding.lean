import FibRun.Words

namespace FibRun

/-- Lengths after scanning the first bit of the current maximal run. -/
def runsFrom (bit : Bool) (len : ℕ) : List Bool → List ℕ
  | [] => [len]
  | b :: xs => if b = bit then runsFrom bit (len+1) xs
      else len :: runsFrom b 1 xs

def blocks : List ℕ → Word
  | [] => ∅
  | q :: qs => block q (blocks qs)

def encode : List Bool → Word
  | [] => ∅
  | b :: xs => shift (if b then 0 else 1) (blocks (runsFrom b 1 xs))

inductive AdjIn : List Bool → List Bool → Prop
  | head (b : Bool) (xs : List Bool) : AdjIn (b :: xs) ((!b) :: xs)
  | tail (b : Bool) {xs ys} : AdjIn xs ys → AdjIn (b :: xs) (b :: ys)

def alternating (b : Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => b :: alternating (!b) n


theorem sum_runs (b : Bool) (len : ℕ) (xs : List Bool) :
    (runsFrom b len xs).sum = len + xs.length := by
  induction xs generalizing b len with
  | nil => simp [runsFrom]
  | cons a xs ih =>
    simp only [runsFrom, List.length_cons]
    split <;> simp [ih] <;> omega

theorem count_runs (b : Bool) (len : ℕ) (xs : List Bool) :
    (runsFrom b len xs).length ≤ xs.length + 1 := by
  induction xs generalizing b len with
  | nil => simp [runsFrom]
  | cons a xs ih =>
    simp only [runsFrom, List.length_cons]
    split
    · exact (ih _ _).trans (by omega)
    · simpa using ih a 1

theorem runs_head (b : Bool) (len : ℕ) (xs : List Bool) :
    ∃ q qs, runsFrom b len xs = q :: qs ∧ len ≤ q := by
  induction xs generalizing b len with
  | nil => exact ⟨len, [], rfl, le_rfl⟩
  | cons a xs ih =>
    simp only [runsFrom]
    split
    · obtain ⟨q, qs, he, hq⟩ := ih b (len+1)
      exact ⟨q, qs, he, by omega⟩
    · exact ⟨len, _, rfl, le_rfl⟩

theorem first_mem {b : Bool} {len i : ℕ} (h : i < len) (xs : List Bool) :
    i ∈ blocks (runsFrom b len xs) := by
  obtain ⟨q, qs, he, hq⟩ := runs_head b len xs
  rw [he, blocks]
  exact mem_block.mpr (Or.inl (by omega))

@[simp] theorem shift_zero (S : Word) : shift 0 S = S := by
  ext i
  simp [mem_shift]

@[simp] theorem zero_block (S : Word) : block 0 S = shift 1 S := by simp [block]

theorem card_shift (d : ℕ) (S : Word) : (shift d S).card = S.card :=
  Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)

theorem card_blocks (qs : List ℕ) : (blocks qs).card = qs.sum := by
  induction qs with
  | nil => simp [blocks]
  | cons q qs ih =>
    have hd : Disjoint (Finset.range q) (shift (2*q+1) (blocks qs)) := by
      rw [Finset.disjoint_left]
      intro a ha hs
      have := (mem_shift.mp hs).1
      have := Finset.mem_range.mp ha
      omega
    simp [blocks, block, Finset.card_union_of_disjoint hd, card_shift, ih]

theorem good_blocks (qs : List ℕ) : Good (2*qs.sum+qs.length) (blocks qs) := by
  induction qs with
  | nil => exact good_empty _
  | cons q qs ih =>
    simpa only [List.sum_cons, List.length_cons, blocks,
      show 2*(q+qs.sum)+(qs.length+1) = 2*q+1+(2*qs.sum+qs.length) by omega] using good_block q ih

theorem encode_card (xs : List Bool) : (encode xs).card = xs.length := by
  cases xs with
  | nil => simp [encode]
  | cons b xs => simp [encode, card_shift, card_blocks, sum_runs, Nat.add_comm]

theorem encode_good (xs : List Bool) : Good (3*xs.length+1) (encode xs) := by
  cases xs with
  | nil => exact good_empty _
  | cons b xs =>
    have hg := good_blocks (runsFrom b 1 xs)
    have hsum := sum_runs b 1 xs
    have hcnt := count_runs b 1 xs
    cases b with
    | false =>
      rw [encode]
      apply good_extend (by simpa using good_block 0 hg)
      simp only [List.length_cons]; omega
    | true =>
      simp only [encode, if_true, shift_zero]
      exact good_extend hg (by simp only [List.length_cons]; omega)

end FibRun
