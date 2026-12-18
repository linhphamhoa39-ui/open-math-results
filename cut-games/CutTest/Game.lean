import Mathlib.Data.List.Basic

namespace CutTest

def Partition (n r : ℕ) (xs : List ℕ) : Prop :=
  xs.length = r ∧ xs.sum = n ∧ ∀ x ∈ xs, 0 < x

/-- All ordered compositions into exactly `r` positive heaps. Order does not
affect the set of attainable XORs. -/
def parts : ℕ → ℕ → List (List ℕ)
  | 0, n => if n = 0 then [[]] else []
  | r+1, n => (List.range n).flatMap fun j =>
      (parts r (n-(j+1))).map ((j+1) :: ·)

theorem mem_parts {xs : List ℕ} {n r : ℕ} : xs ∈ parts r n ↔ Partition n r xs := by
  induction r generalizing n xs with
  | zero =>
    cases xs <;> by_cases h : n=0 <;> simp_all [parts, Partition, eq_comm]
  | succ r ih =>
    cases xs with
    | nil => simp [parts, Partition, List.mem_flatMap]
    | cons x ys =>
      simp only [parts, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq]
      constructor
      · rintro ⟨j,hj,z,hz,hx,hy⟩
        subst x; subst z
        obtain ⟨hl,hs,hp⟩ := ih.mp hz
        refine ⟨by simpa using hl, by simp; omega, ?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | hm
        · omega
        · exact hp a hm
      · rintro ⟨hl,hs,hp⟩
        simp at hl hs
        have xpos := hp x List.mem_cons_self
        refine ⟨x-1, by omega, ys, ih.mpr ⟨hl, by omega, ?_⟩, by omega, rfl⟩
        exact fun y hy => hp y (List.mem_cons_of_mem _ hy)

private theorem term_le_sum {x : ℕ} {xs : List ℕ} (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · simp
    · have := ih hm; simp; omega

theorem term_lt_size {xs : List ℕ} {n r x : ℕ}
    (h : Partition n r xs) (hr : 2 ≤ r) (hx : x ∈ xs) : x < n := by
  obtain ⟨hl,hs,hp⟩ := h
  cases xs with
  | nil => simp at hx
  | cons y ys =>
    have hy := hp y List.mem_cons_self
    rcases List.mem_cons.mp hx with rfl | hm
    · cases ys with
      | nil => simp at hl; omega
      | cons z zs =>
        have hz := hp z (List.mem_cons_of_mem _ List.mem_cons_self)
        simp at hs; omega
    · have := term_le_sum hm; simp at hs; omega

def nimSum (f : ℕ → ℕ) (xs : List ℕ) : ℕ :=
  (xs.map f).foldr Nat.xor 0

def values (C : List ℕ) (f : ℕ → ℕ) (n : ℕ) : List ℕ :=
  C.flatMap fun c => if c = 0 then [] else (parts (c+1) n).map (nimSum f)

theorem mem_values {C : List ℕ} {f : ℕ → ℕ} {n g : ℕ} :
    g ∈ values C f n ↔ ∃ c ∈ C, 0 < c ∧ ∃ xs, Partition n (c+1) xs ∧ nimSum f xs = g := by
  simp only [values, List.mem_flatMap]
  constructor
  · rintro ⟨c,hc,hm⟩
    split at hm
    · simp at hm
    · obtain ⟨xs,hxs,hg⟩ := List.mem_map.mp hm
      exact ⟨c,hc,by omega,xs,mem_parts.mp hxs,hg⟩
  · rintro ⟨c,hc,hp,xs,hxs,hg⟩
    exact ⟨c,hc,by simpa [hp.ne'] using List.mem_map.mpr ⟨xs,mem_parts.mpr hxs,hg⟩⟩

private def scan (xs : List ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => start
  | fuel+1 => if start ∈ xs then scan xs (start+1) fuel else start

def mex (xs : List ℕ) : ℕ := scan xs 0 (xs.sum+1)

private theorem scan_spec (xs : List ℕ) (start fuel : ℕ) (last : start+fuel ∉ xs) :
    scan xs start fuel ∉ xs ∧ ∀ j, start ≤ j → j < scan xs start fuel → j ∈ xs := by
  induction fuel generalizing start with
  | zero => exact ⟨by simpa [scan] using last, fun j h₁ h₂ => by simp [scan] at h₂; omega⟩
  | succ fuel ih =>
    rw [scan]
    split
    · rename_i hm
      have ⟨hn,hl⟩ := ih (start+1) (by simpa only [Nat.add_assoc, Nat.add_comm 1 fuel] using last)
      refine ⟨hn,fun j hj hlt => ?_⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | h
      · exact hm
      · exact hl j h hlt
    · exact ⟨by assumption, fun _ h₁ h₂ => by omega⟩

theorem mex_spec (xs : List ℕ) : mex xs ∉ xs ∧ ∀ j < mex xs, j ∈ xs := by
  have ⟨hn,hl⟩ := scan_spec xs 0 (xs.sum+1) (by
    intro hm
    have := term_le_sum hm
    omega)
  exact ⟨hn,fun j => hl j (Nat.zero_le _)⟩

/-- The Sprague–Grundy recurrence. All summands of a legal split are smaller. -/
def grundy (C : List ℕ) (n : ℕ) : ℕ :=
  mex (values C (fun x => if _h : x < n then grundy C x else 0) n)
termination_by n

theorem grundy_eq (C : List ℕ) (n : ℕ) : grundy C n = mex (values C (grundy C) n) := by
  conv_lhs => rw [grundy]
  congr 1
  unfold values
  apply congrArg (fun op : ℕ → List ℕ => C.flatMap op)
  funext c
  by_cases h : c=0
  · simp [h]
  · simp only [if_neg h]
    apply List.map_congr_left
    intro xs hm
    unfold nimSum
    congr 1
    apply List.map_congr_left
    intro x hx
    simp [term_lt_size (mem_parts.mp hm) (by omega) hx]

end CutTest
