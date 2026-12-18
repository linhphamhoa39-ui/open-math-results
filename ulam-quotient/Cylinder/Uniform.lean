import Cylinder.Rule

/-!
# Two forced rows for every exponent

Write `n = 2^e + 2` and `P = n(n-1)`. In a putative decomposition with
first residue five, the complementary coefficient is divisible by `n`.
Below `2P`, the proposed list then allows only `0`, `n`, and `P`.
Testing these three values in each row gives both singleton results below.
-/

namespace Cylinder

private theorem pow_ge {e : Nat} (he : 3 ≤ e) : 8 ≤ 2^e :=
  Nat.pow_le_pow_right (n:=2) (by decide) he

private theorem pow_mod_four {e : Nat} (he : 3 ≤ e) : 2^e % 4 = 0 := by
  have h : e = (e-2)+2 := by omega
  calc 2^e % 4 = 2^((e-2)+2) % 4 := by rw [← h]
       _ = 0 := by simp [Nat.pow_add]

private theorem period_large {e : Nat} (he : 3 ≤ e) : 4*modulus e+8 < period e := by
  have h := pow_ge he
  have h' : 9*modulus e ≤ (2^e+1)*modulus e := Nat.mul_le_mul_right _ (by omega)
  simp only [period,modulus] at *
  omega

private theorem above_diag {u v : Nat} (h : u<v) : binom u v = 0 := by
  induction u generalizing v with
  | zero => cases v <;> first | omega | rfl
  | succ u ih =>
    cases v with
    | zero => omega
    | succ v => simp [binom, ih (by omega : u<v), ih (by omega : u<v+1)]

private theorem diag (t : Nat) : binom t t = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [binom, ih, above_diag (by omega : t<t+1)]

private theorem first_diag (t : Nat) : binom (t+1) t = t+1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [binom, ih, diag]

private theorem second_step (t : Nat) :
    binom ((t+1)+2) (t+1) = binom (t+2) t + (t+2) := by
  rw [binom, first_diag (t+1)]

private theorem second_mod (l : Nat) : binom ((4*l+1)+2) (4*l+1) % 2 = 1 := by
  induction l with
  | zero => decide
  | succ l ih =>
    rw [show 4*(l+1)+1=((((4*l+1)+1)+1)+1)+1 by omega]
    rw [second_step,second_step,second_step,second_step]
    omega

private theorem mixed_digits {m a r a' r' : Nat} (hm : 0<m) (hr : r<m) (hr' : r'<m)
    (heq : a*m+r=a'*m+r') : a=a' ∧ r=r' := by
  have h₁ := congrArg (· % m) heq
  have h₂ := congrArg (· / m) heq
  simp [Nat.mul_comm _ m, Nat.add_mod_left, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr',
    Nat.mul_add_div hm, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr'] at h₁ h₂
  exact ⟨h₂,h₁⟩

private theorem canonical_iff {e p q r : Nat} (hq : q < 2^e+1) (hr : r<modulus e) :
    Listed e (Coefficient e p q r) ↔ Admissible e p q r := by
  refine ⟨?_,fun h => ⟨p,q,r,rfl,h⟩⟩
  rintro ⟨p',q',r',heq,had⟩
  have he : (p*(2^e+1)+q)*modulus e+r = (p'*(2^e+1)+q')*modulus e+r' := by
    simpa [Coefficient,modulus,Nat.add_mul,Nat.mul_assoc] using heq
  have hm : 0 < modulus e := by unfold modulus; omega
  obtain ⟨hu, er⟩ := mixed_digits hm hr had.2.1 he
  obtain ⟨ep, eq⟩ := mixed_digits (by omega : 0<2^e+1) hq had.1 hu
  simpa [ep,eq,er] using had

/-- Listed multiples of the modulus in the first two periods. -/
private theorem axis {e c : Nat} (hc : c<2*period e) (hcmod : c%modulus e=0)
    (listed : Listed e c) : c=0 ∨ c=modulus e ∨ c=period e := by
  obtain ⟨p,q,r,eq,ad⟩ := listed
  have folded : c = (p*(2^e+1)+q)*modulus e+r := by
    simpa [Coefficient,modulus,Nat.add_mul,Nat.mul_assoc] using eq
  rw [folded,Nat.mul_comm _ (modulus e),Nat.mul_add_mod, Nat.mod_eq_of_lt ad.2.1] at hcmod
  rcases ad with ⟨_,_,_,h | h | h⟩
  · have dm : c=p*period e := by simpa [Coefficient,period,h.1,h.2] using eq
    by_cases hp : 2≤p
    · have := Nat.mul_le_mul_right (period e) hp
      omega
    · have : p=0 ∨ p=1 := by omega
      rcases this with h₀ | h₁
      · exact Or.inl (by simpa [h₀] using dm)
      · exact Or.inr (Or.inr (by simpa [h₁] using dm))
  · obtain ⟨hp,hq,hr⟩ := h
    right; left
    simpa [Coefficient,modulus,hp,hq,hr] using eq
  · have ht := h.1
    simp [hcmod] at ht
    omega

private theorem listed_zero {e : Nat} : Listed e 0 := by
  have hp := Nat.two_pow_pos e
  refine ⟨0,0,0,by simp [Coefficient],?_,?_,by decide,Or.inl ⟨rfl,rfl⟩⟩ <;> omega

theorem listed_axis_n {e : Nat} (he : 3≤e) : Listed e (2^e+2) := by
  have hp := pow_ge he
  refine ⟨0,1,0,by simp [Coefficient],?_,?_,by decide,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩ <;> omega

theorem listed_axis_period {e : Nat} (he : 3≤e) : Listed e ((2^e+1)*(2^e+2)) := by
  have hp := pow_ge he
  refine ⟨1,0,0,by simp [Coefficient],?_,?_,by decide,Or.inl ⟨rfl,rfl⟩⟩ <;> omega

theorem listed_target {e : Nat} (he : 3≤e) :
    Listed e ((2^e+1)*(2^e+2)+2*(2^e+2)+6) := by
  have hp := pow_ge he
  refine ⟨1,2,6,by simp [Coefficient],?_,?_,by decide, Or.inr (Or.inr ⟨?_,?_,Or.inr (Or.inr ⟨by decide,?_,by decide⟩)⟩)⟩ <;> omega

private theorem lower_four {e : Nat} (he : 3≤e) : Listed e (2*modulus e+4) := by
  have hp := pow_ge he
  refine ⟨0,2,4,by simp [modulus,Coefficient],?_,?_,by decide, Or.inr (Or.inr ⟨?_,?_,Or.inl ⟨rfl,?_⟩⟩)⟩
  all_goals try omega
  let t := 2^e+1-4
  have hmod := pow_mod_four he
  have ht : t=4*(t/4)+1 := by dsimp [t]; omega
  change binom (2+t) t %2=1
  calc binom (2+t) t %2 = binom ((4*(t/4)+1)+2) (4*(t/4)+1) % 2 := by conv => lhs; rw [ht,Nat.add_comm 2 _]
       _ = 1 := second_mod _

private theorem upper_four {e : Nat} (he : 3≤e) : Listed e (period e+4) := by
  have hp := pow_ge he
  refine ⟨1,0,4,by simp [period,Coefficient],?_,?_,by decide, Or.inr (Or.inr ⟨?_,?_,Or.inr (Or.inr ⟨by decide,?_,by decide⟩)⟩)⟩ <;> omega

private theorem no_n_four {e : Nat} (he : 3≤e) : ¬Listed e (modulus e+4) := by
  have hp := pow_ge he
  have hn : modulus e+4 = Coefficient e 0 1 4 := by simp [Coefficient,modulus]
  rw [hn,canonical_iff (by omega) (by unfold modulus; omega)]
  have hm := pow_mod_four he
  rintro ⟨_,_,_,h | h | h⟩
  · omega
  · omega
  · rcases h.2.2 with ⟨_,hb⟩ | ⟨h,_⟩ | ⟨h,_⟩
    · rw [Nat.add_comm 1,first_diag] at hb
      omega
    · omega
    · omega

private theorem no_period_n_four {e : Nat} (he : 3≤e) : ¬Listed e (period e+modulus e+4) := by
  have hp := pow_ge he
  have hn : period e+modulus e+4 = Coefficient e 1 1 4 := by simp [Coefficient,modulus,period]
  rw [hn,canonical_iff (by omega) (by unfold modulus; omega)]
  rintro ⟨_,_,_,h | h | h⟩
  · omega
  · omega
  · rcases h.2.2 with ⟨h,_⟩ | ⟨_,hh⟩ | ⟨_,hh,_⟩ <;> omega

private theorem remainder_zero {n j c : Nat} (hn : 5<n) (hj : j%n=5)
    (hs : (j+c)%n=5) : c%n=0 := by
  have hlt := Nat.mod_lt c (by omega : 0<n)
  rw [Nat.add_mod,hj] at hs
  by_cases h : 5+c%n<n
  · rw [Nat.mod_eq_of_lt h] at hs
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at hs
    omega

/-- For an odd-odd sum, the first summand has even first coefficient and degree `j`. -/
def MixedSplit (e D s j : Nat) : Prop :=
  0<j ∧ j<D ∧ j%(2^e+2)=s ∧ Listed e (j-1) ∧ Listed e (D-j-1)

private theorem mod_five {n b : Nat} (hn : 5<n) (h : b%n=0) : (b+5)%n=5 := by
  rw [Nat.add_mod,h,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hn]

/-- At degree `2n + 6` only the split with right-hand degree one survives. -/
theorem split_small {e : Nat} (he : 3≤e) :
    ∃ j, MixedSplit e (2*(2^e+2)+6) 5 j ∧ ∀ i, MixedSplit e (2*(2^e+2)+6) 5 i → i=j := by
  have hpow := pow_ge he
  have hn : 10≤modulus e := by unfold modulus; omega
  have hb := period_large he
  have hm : (2*modulus e+5)%modulus e=5 := mod_five (by omega) (Nat.mul_mod_left ..)
  change ∃ j, MixedSplit e (2*modulus e+6) 5 j ∧ ∀ i, MixedSplit e (2*modulus e+6) 5 i → i=j
  refine ⟨2*modulus e+5,⟨by omega,by omega,hm,?_,?_⟩,?_⟩
  · simpa using lower_four he
  · rw [show 2*modulus e+6-(2*modulus e+5)-1=0 by omega]
    exact listed_zero
  · rintro i ⟨hi,hD,hr,hl,hu⟩
    change i<2*modulus e+6 at hD
    let c := 2*modulus e+6-i-1
    have hsum : i+c = 2*modulus e+5 := by dsimp [c]; omega
    have hmod := remainder_zero (n:=modulus e) (j:=i) (c:=c) (by omega) hr (hsum ▸ hm)
    rcases axis (c:=c) (by omega) hmod hu with cz | cn | cb
    · omega
    · have h1 : i-1=modulus e+4 := by omega
      exact False.elim (no_n_four he (h1 ▸ hl))
    · omega

/-- At degree `P + n + 6` only the split with right-hand degree `n + 1` survives. -/
theorem split_large {e : Nat} (he : 3≤e) :
    ∃ j, MixedSplit e ((2^e+1)*(2^e+2)+(2^e+2)+6) 5 j ∧
      ∀ i, MixedSplit e ((2^e+1)*(2^e+2)+(2^e+2)+6) 5 i → i=j := by
  have hpow := pow_ge he
  have hn : 10≤modulus e := by unfold modulus; omega
  have hb := period_large he
  have hm : period e%modulus e=0 := Nat.mul_mod_left ..
  have hm₁ : (period e+5)%modulus e=5 := mod_five (by omega) hm
  have hm₂ : (period e+modulus e+5)%modulus e=5 := mod_five (by omega) (by simp [hm])
  change ∃ j, MixedSplit e (period e+modulus e+6) 5 j ∧ ∀ i, MixedSplit e (period e+modulus e+6) 5 i → i=j
  refine ⟨period e+5,⟨by omega,by omega,hm₁,?_,?_⟩,?_⟩
  · simpa using upper_four he
  · have h : period e+modulus e+6-(period e+5)-1=modulus e := by omega
    rw [h]
    exact listed_axis_n he
  · rintro i ⟨hi,hD,hr,hl,hu⟩
    change i<period e+modulus e+6 at hD
    let c := period e+modulus e+6-i-1
    have hsum : i+c=period e+modulus e+5 := by dsimp [c]; omega
    have hmod := remainder_zero (n:=modulus e) (j:=i) (c:=c) (by omega) hr (hsum ▸ hm₂)
    rcases axis (c:=c) (by omega) hmod hu with cz | cn | cb
    · have h1 : i-1=period e+modulus e+4 := by omega
      exact False.elim (no_period_n_four he (h1 ▸ hl))
    · omega
    · have h1 : i-1=modulus e+4 := by omega
      exact False.elim (no_n_four he (h1 ▸ hl))

end Cylinder
