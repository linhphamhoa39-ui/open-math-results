import PassRigidity.Blocks

namespace PassRigidity

def E (j : ℕ) := if j=0 then 0 else if j%2=0 then j-1 else j+1

def B (j : ℕ) := j+(if j%2=0 then 1 else 0)

def H (a b n : ℕ) := if n<a+b then E (n/a)
  else if n<a+b+a then B ((n-a)/a) else G a b (n-a)

private lemma involution (v : ℕ) : E (E v)=v := by
  by_cases hz : v=0
  · simp [hz,E]
  · by_cases he : v%2=0
    · have hn : v-1≠0 := by omega
      have hp : ¬(v-1)%2=0 := by omega
      simp [E,hz,he,hn,hp]; omega
    · have hq : (v+1)%2=0 := by omega
      simp [E,hz,he,hq]

private lemma early_mex {j : ℕ} (hj : 0<j) :
    IsMex (fun v => (∃ i<j, E i=v) ∨ j=v) (E j) := by
  constructor
  · rintro (⟨i,hi,he⟩|he)
    · have := congrArg E he; rw [involution,involution] at this; omega
    · unfold E at he; split_ifs at he <;> omega
  · intro v hv
    by_cases hvj : j=v
    · exact Or.inr hvj
    · exact Or.inl ⟨E v,by unfold E at *; split_ifs at hv ⊢ <;> omega,involution _⟩

private lemma middle_mex (j : ℕ) :
    IsMex (fun v => (∃ i, 1 ≤ i ∧ i ≤ j ∧ E i=v) ∨ 0=v) (B j) := by
  constructor
  · rintro (⟨i,hi,hi',he⟩|he)
    · unfold E B at he; split_ifs at he <;> omega
    · unfold B at he; split_ifs at he; omega
  · intro v hv
    by_cases hz : 0=v
    · exact Or.inr hz
    · refine Or.inl ⟨E v,?_,?_,involution _⟩ <;> unfold E B at * <;> split_ifs at hv ⊢ <;> omega

variable {S : Set ℕ} {a b : ℕ}

lemma min_move (h : BoundedGaps S a b) (n : ℕ) : (∃ y, Pred S n y) ↔ a≤n := by
  constructor
  · rintro ⟨y,hy,hs⟩; have := (h.bounds _ hs).1; omega
  · intro hn; have ha := h.pos
    exact ⟨n-a,by unfold Pred; rw [Nat.sub_sub_self hn]; exact ⟨by omega,h.left⟩⟩

lemma pred_bounds (h : BoundedGaps S a b) {n y : ℕ} (hy : Pred S n y) : y+a≤n ∧ n≤y+b := by
  have he := h.bounds _ hy.2; have := hy.1; omega

lemma quotient_reach (h : BoundedGaps S a b) {n i : ℕ}
    (hn : i*a+a≤n) (hu : n < i*a+a+b) : ∃ y, Pred S n y ∧ y/a=i := by
  obtain ⟨y,hy,h₁,h₂⟩ := h.reach hn hu
  exact ⟨y,hy,block_value h₁ h₂⟩

lemma early (h : BoundedGaps S a b) {n : ℕ} (hn : n<a+b) :
    IsMex (PassValue S (G a b) (H a b) n) (H a b n) := by
  have ha := h.pos
  have form : H a b n=E (n/a) := if_pos hn
  rw [form]
  by_cases hal : a≤n
  · have hj : 0<n/a := (Nat.div_pos hal ha)
    have op : OptionValue S (H a b) n = fun v => ∃ i<n/a,E i=v := by
      funext v; apply propext; constructor
      · rintro ⟨y,hy,he⟩; have hy' := hy.1; have := div_gap ha (pred_bounds h hy).1
        exact ⟨y/a,by omega,by simpa [H,show y<a+b by omega] using he⟩
      · rintro ⟨i,hi,he⟩
        have lo := (Nat.le_div_iff_mul_le ha).mp (Nat.succ_le_iff.mpr hi)
        rw [Nat.succ_mul] at lo
        obtain ⟨y,hy,he'⟩ := quotient_reach (i:=i) h lo (by omega)
        have := hy.1
        exact ⟨y,hy,by simpa [H,show y<a+b by omega,he'] using he⟩
    have eqn : PassValue S (G a b) (H a b) n = (fun v => (∃ i<n/a,E i=v) ∨ n/a=v) := by
      funext v; simp only [PassValue,op,min_move h,hal,true_and,G,Nat.mod_eq_of_lt hn]
    rw [eqn]; exact early_mex hj
  · have hz : n/a=0 := Nat.div_eq_of_lt (by omega)
    have no := (min_move h n).not.mpr hal
    constructor
    · rintro (⟨y,hy,_⟩|⟨hy,_⟩); exact no ⟨y,hy⟩; exact no hy
    · simp [hz,E]

lemma middle (h : BoundedGaps S a b) {n : ℕ} (hl : a+b≤n) (hu : n<a+b+a) :
    IsMex (PassValue S (G a b) (H a b) n) (H a b n) := by
  have ha := h.pos
  have hab := h.le
  let j := (n-a)/a
  have form : H a b n=B j := by simp [H,not_lt.mpr hl,hu,j]
  have gn : G a b n=0 := by
    rw [G,Nat.mod_eq_sub_mod hl,Nat.mod_eq_of_lt (by omega)]; exact Nat.div_eq_of_lt (by omega)
  have op : OptionValue S (H a b) n = fun v => ∃ i,1 ≤ i ∧ i ≤ j ∧ E i=v := by
    funext v; apply propext; constructor
    · rintro ⟨y,hy,he⟩
      obtain ⟨h₁,h₂⟩ := pred_bounds h hy
      exact ⟨y/a,Nat.div_pos (by omega) ha,Nat.div_le_div_right (show y≤n-a by omega),
        by simpa [H,show y<a+b by omega] using he⟩
    · rintro ⟨i,hi,hi',he⟩
      have hia : a ≤ i*a := by simpa only [one_mul] using Nat.mul_le_mul_right a hi
      have hb := (Nat.le_div_iff_mul_le ha).mp hi'
      obtain ⟨y,hy,he'⟩ := quotient_reach h (i:=i) (n:=n) (by dsimp [j] at *; omega) (by omega)
      have := (pred_bounds h hy).1
      exact ⟨y,hy,by simpa [H,show y<a+b by omega,he'] using he⟩
  have eqn : PassValue S (G a b) (H a b) n = (fun v => (∃ i,1 ≤ i ∧ i ≤ j ∧ E i=v) ∨ 0=v) := by
    funext v; simp only [PassValue,op,min_move h,show a≤n by omega,true_and,gn]
  rw [eqn,form]; exact middle_mex _

end PassRigidity
