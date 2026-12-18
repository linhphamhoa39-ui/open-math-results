import FibRun.Encoding

namespace FibRun

/-- The published run condition tested only at maximal runs. Coordinates are
zero-based. The absent predecessor condition also holds at coordinate zero. -/
def MaximalRuns (L : ℕ) (S : Word) : Prop :=
  (∀ i ∈ S, i < L) ∧ ∀ a r : ℕ, (∀ i, i+1=a → i ∉ S) →
    0 < r → (∀ j < r, a+j ∈ S) → a+r ∉ S →
    a+2*r < L ∧ ∀ j ≤ r, a+r+j ∉ S

theorem good_iff_maximalRuns (L : ℕ) (S : Word) : Good L S ↔ MaximalRuns L S := by
  constructor
  · intro h
    exact ⟨h.1, fun a r _ => h.2 a r⟩
  · intro h
    refine ⟨h.1, ?_⟩
    intro a
    induction a with
    | zero => exact fun r => h.2 0 r (by omega)
    | succ a ih =>
      intro r hr hj he
      by_cases hpre : a ∈ S
      · have hspan (j) (hp : j < r+1) : a+j ∈ S := by
          cases j with
          | zero => simpa using hpre
          | succ j => exact (by simpa only [show a+(j+1)=a+1+j by omega] using hj j (by omega))
        obtain ⟨hsize, hzero⟩ := ih (r+1) (by omega) hspan (by rwa [show a+(r+1)=a+1+r by omega])
        refine ⟨by omega, ?_⟩
        intro j hle
        exact (by simpa only [show a+(r+1)=a+1+r by omega] using hzero j (by omega))
      · exact h.2 _ _ (fun i hi => by rwa [show i=a by omega]) hr hj he

/-- Equal-length binary inputs differ in exactly one position precisely on
the inductively presented hypercube edges used by the dilation theorem. -/
def mismatches : List Bool → List Bool → ℕ
  | a::xs, b::ys => (if a=b then 0 else 1) + mismatches xs ys
  | _, _ => 0

theorem mismatch_zero {u v : List Bool} (hl : u.length=v.length) :
    mismatches u v=0 ↔ u=v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [mismatches]
  | cons a xs ih =>
    cases v with
    | nil => simp at hl
    | cons b ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      cases a <;> cases b <;> simp [mismatches, ih hl]

theorem adjIn_iff_one {u v : List Bool} (hl : u.length=v.length) :
    AdjIn u v ↔ mismatches u v=1 := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => constructor <;> intro h <;> cases h
    | cons a xs => simp at hl
  | cons a xs ih =>
    cases v with
    | nil => simp at hl
    | cons b ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      constructor
      · intro h
        cases h with
        | head _ _ => cases a <;> simp [mismatches,(mismatch_zero (u := xs) rfl).mpr rfl]
        | tail b hs => simp [mismatches, (ih hl).mp hs]
      · intro h
        by_cases he : a=b
        · subst b
          exact .tail a ((ih hl).mpr (by simpa [mismatches] using h))
        · have hz : mismatches xs ys=0 := by simp [mismatches, he] at h; omega
          obtain rfl := (mismatch_zero hl).mp hz
          cases a <;> cases b <;> first | exact .head _ _ | contradiction

end FibRun
