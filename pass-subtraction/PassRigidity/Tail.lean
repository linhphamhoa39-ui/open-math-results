import PassRigidity.Transient

namespace PassRigidity

lemma G_period (a b n : ℕ) : G a b (a+b+n)=G a b n := by simp [G]

lemma of_tail {a b n : ℕ} (hn : a+b+a≤n) : H a b n=G a b (n-a) := by
  simp [H,show ¬n<a+b by omega,not_lt.mpr hn]

lemma transient_lower {a b y : ℕ} (ha : 0<a) (hl : a≤y) (hu : y<a+b+a) :
    (y-a)/a≤H a b y := by
  have he : (y-a)/a+1=y/a := by rw [←Nat.add_div_right _ ha,Nat.sub_add_cancel hl]
  simp only [H,if_pos hu,E,B]; split_ifs <;> omega

lemma one_cycle {a b n : ℕ} (hl : a+b≤n) (hu : n<a+b+(a+b)) :
    G a b n=(n-(a+b))/a := by
  rw [G,Nat.mod_eq_sub_mod hl,Nat.mod_eq_of_lt (by omega)]

variable {S : Set ℕ} {a b : ℕ}

lemma tail_start (h : BoundedGaps S a b) {n : ℕ} (hn : a+b+a≤n) (hu : n<a+b+(a+b)) :
    IsMex (PassValue S (G a b) (H a b) n) (H a b n) := by
  let p := a+b
  let z := n-(p+a)
  have ha := h.pos
  have he : n=p+a+z := by dsimp [z,p]; omega
  have hz : z<b := by dsimp [p] at he; omega
  have hform {y : ℕ} (hy : p+a≤y) (hy' : y≤n) : H a b y=(y-(p+a))/a := by
    rw [of_tail hy,one_cycle (by change p≤y-a; omega) (by omega)]
    congr 1; dsimp [p] at *; omega
  rw [hform hn le_rfl]
  change IsMex _ (z/a)
  have gn : G a b n=z/a+1 := by
    rw [one_cycle (by omega) hu]; change (n-p)/a=z/a+1
    have h₁ : n-p=z+a := by omega
    rw [h₁,Nat.add_div_right _ ha]
  constructor
  · rintro (⟨y,hy,heq⟩|⟨_,heq⟩)
    · obtain ⟨lo,hi⟩ := pred_bounds h hy
      by_cases ht : p+a≤y
      · rw [hform ht (by omega)] at heq
        have hv := div_gap ha (x:=y-(p+a)) (y:=z) (by omega); omega
      · have hsmall := transient_lower (b:=b) ha (y:=y) (by dsimp [p] at *; omega) (by omega)
        have hv := div_gap ha (x:=z) (y:=y-a) (by dsimp [p] at *; omega); omega
    · omega
  · intro v hv
    have vb := (Nat.le_div_iff_mul_le ha).mp (Nat.succ_le_iff.mpr hv); rw [Nat.succ_mul] at vb
    obtain ⟨y,hy,lo,hi⟩ := h.reach (k:=p+a+v*a) (n:=n) (by omega) (by omega)
    refine Or.inl ⟨y,hy,?_⟩
    rw [hform (by omega) hy.1.le]; apply block_value <;> omega

lemma tail_later (h : BoundedGaps S a b) {n : ℕ} (hn : a+b+(a+b)≤n) :
    IsMex (PassValue S (G a b) (H a b) n) (H a b n) := by
  have ha := h.pos
  have hb := h.le
  have ht : a+b+a≤n := by omega
  rw [of_tail ht]
  have eqn : OptionValue S (H a b) n=OptionValue S (G a b) (n-a) := by
    funext v; apply propext; constructor
    · rintro ⟨y,hy,he⟩
      obtain ⟨h₁,h₂⟩ := pred_bounds h hy
      have hty : a+b+a≤y := by omega
      rw [of_tail hty] at he
      exact ⟨y-a,⟨by omega,by rw [show n-a-(y-a)=n-y by omega]; exact hy.2⟩,he⟩
    · rintro ⟨y,hy,he⟩
      obtain ⟨h₁,h₂⟩ := pred_bounds h hy
      have hey : n-(y+a)=n-a-y := by omega
      exact ⟨y+a,⟨by omega,by rw [hey]; exact hy.2⟩,by rwa [of_tail (by omega),Nat.add_sub_cancel]⟩
  have gm := G_mex h (n-a)
  have ncol := G_ne (a:=a) (b:=b) (n:=n-a) (z:=a) ha
    (by rw [Nat.mod_eq_of_lt (by omega)]) (by simpa [Nat.mod_eq_of_lt (show a<a+b by omega)] using hb)
  rw [Nat.sub_add_cancel (show a≤n by omega)] at ncol
  constructor
  · rintro (he|⟨_,he⟩); exact gm.1 (eqn ▸ he); exact ncol he
  · intro v hv; exact Or.inl (eqn.symm ▸ gm.2 v hv)

theorem bounded_formula (h : BoundedGaps S a b) : Solves S (G a b) (H a b) := by
  refine ⟨G_mex h,fun n => ?_⟩
  by_cases hn : n<a+b
  · exact early h hn
  by_cases hm : n<a+b+a
  · exact middle h (by omega) hm
  by_cases ht : n<a+b+(a+b)
  · exact tail_start h (by omega) ht
  · exact tail_later h (by omega)

theorem bounded_values (h : BoundedGaps S a b) : ordinary S=G a b ∧ available S=H a b :=
  solves_unique (game_solves S) (bounded_formula h)

end PassRigidity
