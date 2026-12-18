import FibRun.Hamilton.Multiplicity

namespace FibRun.Hamilton
open OneGray

private noncomputable def flag (p : Prop) : ℤ := by classical exact if p then 1 else 0

private theorem legal_short {m : ℕ} (hm : m≤2) (x : ℤ) : Legal m x ↔ x=0 := by
  rw [legal_iff]; constructor
  · rintro (h|⟨r,j,⟨h₁,h₂,h₃⟩,_⟩); exact h; omega
  · exact Or.inl

lemma legal_one {m : ℕ} (hm : 3≤m) : Legal m 1 := by
  apply legal_of_fiber (r:=m) (j:=1) ⟨by omega,by omega,le_rfl⟩
  exact ⟨0,legal_zero _,by simp [offset]⟩

private theorem legal_three (x : ℤ) : Legal 3 x ↔ x=0 ∨ x=1 := by
  constructor
  · intro h; rcases legal_iff.mp h with he|⟨r,j,⟨h₁,h₂,h₃⟩,y,hy,he⟩
    · exact Or.inl he
    · have hr : r=3 := by omega
      have hj : j=1 := by omega
      subst r j; have := (legal_short (m:=3-3) (by decide) y).mp hy; subst y
      right; simpa [offset] using he
  · rintro (rfl|rfl); exact legal_zero _; exact legal_one (by decide)

private lemma fiber_back {m r j : ℕ} (x : ℤ) : Fiber m r j x ↔ Legal (m-r) (x-offset m r j) := by
  constructor
  · rintro ⟨y,hy,he⟩; rwa [show x-offset m r j=y by omega]
  · intro h; exact ⟨_,h,by omega⟩

private theorem counts (m : ℕ) (x : ℤ) : ((Z m).count x : ℤ)=flag (Legal m x) := by
  classical
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    by_cases hm : m≤2
    · rw [flag,propext (legal_short hm x)]
      have hz : Z m=[0] := by interval_cases m <;> rfl
      rw [hz]; by_cases he : x=0 <;> simp [he,eq_comm]
    by_cases m3 : m=3
    · subst m; rw [flag,propext (legal_three x)]
      have hz : Z 3=[0,1] := rfl
      rw [hz]; by_cases h0 : x=0 <;> by_cases h1 : x=1 <;> simp [h0,h1,eq_comm,List.count_cons]
    have hm' : 4≤m := by omega
    rw [Z_weight hm']
    have val {r j : ℕ} (hr : r≤m) (hj : 1 ≤ j) (hu : j≤(r-1)/2) :
        weight Z x (prefixedZ r j (m-r))=flag (Fiber m r j x) := by
      rw [prefixed_weight,ih (m-r) (by omega),fiber_back]
    have zeroGroup {r : ℕ} (hr : r≤m) (none : ∀ j, ValidKey m r j → ¬Fiber m r j x) : groupWeight Z x m r=0 := by
      apply uptoSum_zeros; intro j hl hu
      rw [val hr hl hu]; exact if_neg (none _ ⟨by omega,by omega,hr⟩)
    by_cases hx : x=0
    · subst x; rw [if_pos rfl,flag,if_pos (legal_zero m),uptoSum_zeros]
      · omega
      · intro r _ hr; apply zeroGroup hr; intro j hj hf; exact fiber_ne_zero hj hf rfl
    rw [if_neg hx,zero_add]
    by_cases hl : Legal m x
    · obtain ⟨r,j,hk,hf⟩ := (legal_iff.mp hl).resolve_left hx
      have uniq {s i : ℕ} (hmk : ValidKey m s i) (hv : Fiber m s i x) := fiber_unique hk hmk hf hv
      obtain ⟨h₁,h₂,h₃⟩ := hk
      rw [flag,if_pos hl,uptoSum_single (q:=r) (by omega) h₃]
      · unfold groupWeight
        rw [uptoSum_single (q:=j) (by omega) (by omega),val h₃ (by omega) (by omega)]
        · exact if_pos hf
        · intro i hi hi' hn; rw [val h₃ hi hi']; apply if_neg
          intro hv; exact hn (uniq ⟨by omega,by omega,h₃⟩ hv).2.symm
      · intro s _ hs hne; apply zeroGroup hs; intro i hmk hv; exact hne (uniq hmk hv).1.symm
    · rw [flag,if_neg hl]; apply uptoSum_zeros; intro s _ hs; apply zeroGroup hs
      intro j hmk hv; exact hl (legal_of_fiber hmk hv)

/-- The original BKV order contains every legal padded word of the given width. -/
theorem mem_Z {m : ℕ} {x : ℤ} : x∈Z m ↔ Legal m x := by
  classical
  have h := counts m x; rw [←List.count_pos_iff]; unfold flag at h; split_ifs at h <;> constructor <;> intro <;> first | omega | assumption | contradiction

/-- The original BKV order visits no padded word twice. -/
theorem nodup_Z (m : ℕ) : (Z m).Nodup := by
  classical
  rw [List.nodup_iff_count_le_one]; intro x; have h := counts m x; unfold flag at h; split_ifs at h <;> omega

theorem Z_nonneg {m : ℕ} {x : ℤ} (h : x∈Z m) : 0≤x := by
  obtain ⟨w,_,_,he⟩ := mem_Z.mp h; rw [←he]; positivity

theorem Z_ne_nil (m : ℕ) : Z m≠[] := by
  have h := mem_Z.mpr (legal_zero m); intro he; simp [he] at h

theorem two_le_length_Z {m : ℕ} (hm : 3≤m) : 2≤(Z m).length := by
  have h0 := mem_Z.mpr (legal_zero m); have h1 := mem_Z.mpr (legal_one hm)
  cases he : Z m with
  | nil => simp [he] at h0
  | cons a l => cases l with
    | nil => simp [he] at h0 h1; omega
    | cons => simp

end FibRun.Hamilton
