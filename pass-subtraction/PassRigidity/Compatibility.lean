import PassRigidity.Tail

namespace PassRigidity

/-- All moves admitted in a pass-preserving expansion, including the original ones. -/
def Admitted (a b z : ℕ) : Prop := a≤z ∧ z≤b ∨ b<z ∧ 3*a≤z%(a+b) ∧ z%(a+b)≤b

private theorem full {a b : ℕ} (ha : 0<a) (hab : a≤b) : BoundedGaps (Set.Icc a b) a b := by
  refine ⟨ha,⟨le_rfl,hab⟩,⟨hab,le_rfl⟩,fun _ hs => hs,?_⟩
  intro s hs hsb; obtain ⟨hl,hu⟩ := hs
  exact ⟨s+1,⟨by omega,by omega⟩,by omega,by omega⟩

lemma no_pass_collision {S : Set ℕ} {g h : ℕ → ℕ} (hm : Solves S g h) {z : ℕ}
    (hs : z∈S) (hz : 0<z) (n : ℕ) : h (n+z)≠h n := by
  intro he
  exact (hm.available _).1 (Or.inl ⟨n,⟨by omega,by simpa using hs⟩,he.symm⟩)

private lemma G_large {a b z n : ℕ} {d : ℕ} (hd : d=z%(a+b)) (hl : a≤d) :
    G a b (n+z-a)=G a b (n+(d-a)) := by
  let p := a+b
  have he : z/p*p+d=z := by rw [hd]; exact Nat.div_add_mod' _ _
  have eqn : n+z-a=z/p*p+(n+(d-a)) := by omega
  unfold G; change (n+z-a)%p/a=(n+(d-a))%p/a
  rw [eqn,Nat.mul_add_mod_self_right]

private lemma large_min {a b z : ℕ} (hb : b<z) (hl : a≤z%(a+b)) (hu : z%(a+b)≤b) :
    a+b+a≤z := by
  by_cases h₁ : z<a+b
  · rw [Nat.mod_eq_of_lt h₁] at hu; omega
  · by_contra small; rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at hl; omega

private lemma E_near (j : ℕ) : E j≤j+1 ∧ j≤E j+1 := by
  unfold E; split_ifs <;> constructor <;> omega

private lemma early_shift {a b n u : ℕ} (ha : 0<a) (hn : n<a+b)
    (hl : a+a≤u) (hu : u+a+a≤a+b) : G a b (n+u)≠H a b n := by
  have h₁ := E_near (n/a)
  rw [H,if_pos hn,G]
  by_cases hwrap : n+u<a+b
  · rw [Nat.mod_eq_of_lt hwrap]
    have h₂ := div_gap ha (x:=n) (y:=n+a) (by omega)
    have h₃ := div_gap ha (x:=n+a) (y:=n+u) (by omega); omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    have h₂ := div_gap ha (x:=n+u-(a+b)) (y:=n+u-(a+b)+a) (by omega)
    have h₃ := div_gap ha (x:=n+u-(a+b)+a) (y:=n) (by omega); omega

private lemma large_avoids {a b z : ℕ} (ha : 0<a) (hb : b<z) (hl : 3*a≤z%(a+b))
    (hu : z%(a+b)≤b) (n : ℕ) : H a b (n+z)≠H a b n := by
  let p := a+b
  let d := z%p
  have ld : 3*a≤d := hl
  have ud : d≤b := hu
  have hz := large_min hb (show a≤z%(a+b) by omega) hu
  rw [of_tail (by omega)]
  by_cases h₁ : n<p
  · rw [G_large (d:=d) rfl (by omega)]
    exact early_shift ha h₁ (by omega) (by omega)
  by_cases h₂ : n<p+a
  · rw [G_large (d:=d) rfl (by omega),H,if_neg h₁,if_pos h₂]
    let x := n-p
    have hx : x<a := by dsimp [x]; omega
    have eqn : n+(d-a)=p+(x+(d-a)) := by dsimp [x]; omega
    have he : x+(d-a)<p := by dsimp [p]; omega
    rw [eqn,G_period,G,Nat.mod_eq_of_lt he]
    have hle := div_gap ha (x:=x+(d-a)) (y:=n-a) (by dsimp [x,p] at *; omega)
    unfold B; split_ifs <;> omega
  · rw [of_tail (by omega)]
    have eqn : n+z-a=(n-a)+z := by omega
    rw [eqn]; exact G_ne ha (by omega) hu

lemma admissible_avoids {a b z : ℕ} (ha : 0<a) (hab : a≤b) (hz : Admitted a b z) (n : ℕ) :
    G a b (n+z)≠G a b n ∧ H a b (n+z)≠H a b n := by
  rcases hz with ⟨hl,hu⟩|⟨large,hl,hu⟩
  · have hmod : z%(a+b)=z := Nat.mod_eq_of_lt (by omega)
    exact ⟨G_ne ha (by omega) (by omega),no_pass_collision (bounded_formula (full ha hab)) ⟨hl,hu⟩ (by omega) n⟩
  · exact ⟨G_ne ha (by omega) hu,large_avoids ha large hl hu n⟩

private lemma tail_read {a b x : ℕ} : H a b (a+b+a+x)=G a b x := by
  rw [of_tail (by omega),show a+b+a+x-a=a+b+x by omega,G_period]

private lemma tail_cut {a b z : ℕ} (ha : 0<a) (hc : ∀ n, H a b (n+z)≠H a b n) :
    a≤z%(a+b) ∧ z%(a+b)≤b := by
  let p := a+b
  let d := z%p
  have hp : 0<p := by dsimp [p]; omega
  have hd : d<p := Nat.mod_lt _ hp
  have he := hc (p+a)
  rw [show p+a+z=a+b+a+z by rfl,tail_read,show p+a=a+b+a+0 by rfl,tail_read] at he
  have ld : a≤d := by
    by_contra hx
    have hz : G a b z=0 := Nat.div_eq_of_lt (show d<a by omega)
    have hzero : G a b 0=0 := by simp [G]
    exact he (hz.trans hzero.symm)
  refine ⟨ld,?_⟩
  by_contra hx
  change ¬d≤b at hx
  have hdist : p-d<a := by dsimp [p] at *; omega
  have neq := hc (p+a+(p-d))
  rw [show p+a+(p-d)+z=a+b+a+(p-d+z) by dsimp [p]; omega,tail_read,tail_read] at neq
  have hz : G a b (p-d)=0 := by rw [G,Nat.mod_eq_of_lt (by change p-d<p; omega)]; exact Nat.div_eq_of_lt hdist
  have hmod : (p-d+z)%p=0 := by
    have heq : p-d+z=z/p*p+p := by have := Nat.div_add_mod' z p; change z/p*p+d=z at this; omega
    rw [heq,Nat.mul_add_mod_self_right,Nat.mod_self]
  exact neq (by unfold G; change (p-d+z)%p/a=(p-d)%p/a; change (p-d)%p/a=0 at hz; rw [hmod,hz,Nat.zero_div])

lemma avoidance_iff {a b z : ℕ} (ha : 0<a) (hab : a≤b) :
    (∀ n, H a b (n+z)≠H a b n) ↔ Admitted a b z := by
  refine ⟨fun hc => ?_,fun hz n => (admissible_avoids ha hab hz n).2⟩
  obtain ⟨hl,hu⟩ := tail_cut ha hc
  have hzpos := Nat.mod_le z (a+b)
  by_cases small : z≤b
  · exact Or.inl ⟨by omega,small⟩
  · have hz := large_min (by omega) hl hu
    let d := z%(a+b)
    have hd : d<a+b := Nat.mod_lt _ (by omega)
    refine Or.inr ⟨by omega,?_,hu⟩
    by_contra hsmall
    change ¬3*a≤d at hsmall
    change a≤d at hl
    by_cases hd' : d<2*a
    · have he := hc 0
      have z0 : H a b 0=0 := by simp [H,show 0<a+b by omega,E]
      have h0 : H a b (0+z)=0 := by
        rw [of_tail (by omega),G_large (d:=d) rfl hl,zero_add,G,Nat.mod_eq_of_lt (by omega)]
        exact Nat.div_eq_of_lt (by omega)
      exact he (h0.trans z0.symm)
    · have he := hc a
      have a2 : H a b a=2 := by simp [H,show a<a+b by omega,Nat.div_self ha,E]
      have h2 : H a b (a+z)=2 := by
        rw [of_tail (by omega),show a+z-a=z by omega]
        change d/a=2; apply block_value <;> omega
      exact he (h2.trans a2.symm)

end PassRigidity
