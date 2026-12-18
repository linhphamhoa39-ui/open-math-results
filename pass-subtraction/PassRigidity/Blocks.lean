import PassRigidity.Game

namespace PassRigidity

/-- Endpoints and the usual bound on the distance to the next allowed move. -/
structure BoundedGaps (S : Set ℕ) (a b : ℕ) : Prop where
  pos : 0<a
  left : a∈S
  right : b∈S
  bounds : ∀ s∈S, a≤s ∧ s≤b
  next : ∀ s∈S, s<b → ∃ t∈S, s<t ∧ t≤s+a

variable {S : Set ℕ} {a b : ℕ}

theorem BoundedGaps.le (h : BoundedGaps S a b) : a≤b := (h.bounds _ h.left).2

theorem BoundedGaps.hit (h : BoundedGaps S a b) {k : ℕ} (hk : a≤k) (hb : k<b+1) :
    ∃ s∈S, k≤s ∧ s<k+a := by
  induction k,hk using Nat.le_induction with
  | base => exact ⟨_,h.left,le_rfl,by have := h.pos; omega⟩
  | succ k hk ih =>
    obtain ⟨s,hs,hl,hu⟩ := ih (by omega)
    by_cases hs' : k<s
    · exact ⟨s,hs,by omega,by omega⟩
    · have hsk : s=k := by omega
      obtain ⟨t,ht,lt,le⟩ := h.next s hs (by omega)
      exact ⟨t,ht,by omega,by omega⟩

/-- When either endpoint cuts off a block, that endpoint is a witness. -/
theorem BoundedGaps.reach (h : BoundedGaps S a b) {n k : ℕ}
    (hl : k+a≤n) (hr : n<k+a+b) : ∃ y, Pred S n y ∧ k≤y ∧ y<k+a := by
  have ha := h.pos
  let l := n+1-(k+a)
  have hl' : l+k+a=n+1 := by dsimp [l]; omega
  have rb : l≤b := by omega
  by_cases hla : l≤a
  · exact ⟨n-a,⟨by omega,by simpa [Nat.sub_sub_self (show a≤n by omega)] using h.left⟩,by omega,by omega⟩
  · obtain ⟨s,hs,hs₁,hs₂⟩ := h.hit (k:=l) (by omega) (by omega)
    have hu := h.bounds _ hs
    exact ⟨n-s,⟨by omega,by simpa [Nat.sub_sub_self (show s≤n by omega)] using hs⟩,by omega,by omega⟩

/-- The ordinary cyclic block index. -/
def G (a b n : ℕ) := n%(a+b)/a

theorem div_gap {a x y : ℕ} (ha : 0<a) (hxy : x+a≤y) : x/a+1≤y/a := by
  simpa [Nat.add_div_right _ ha] using (Nat.div_le_div_right hxy : (x+a)/a≤y/a)

theorem block_value {a x v : ℕ} (hl : v*a≤x) (hu : x<v*a+a) : x/a=v := by
  apply Nat.div_eq_of_lt_le <;> first | exact hl | simpa [Nat.succ_mul] using hu

theorem G_ne {a b n z : ℕ} (ha : 0<a) (hl : a≤z%(a+b)) (hu : z%(a+b)≤b) :
    G a b (n+z)≠G a b n := by
  let p := a+b
  let x := n%p
  let d := z%p
  have hp : 0<p := by dsimp [p]; omega
  have hx : x<p := Nat.mod_lt _ hp
  have hd : d<p := Nat.mod_lt _ hp
  change a≤d at hl
  change d≤b at hu
  have he := Nat.add_mod n z p
  change (n+z)%p=(x+d)%p at he
  unfold G
  change (n+z)%p/a ≠ x/a
  rw [he]
  by_cases q : x+d<p
  · rw [Nat.mod_eq_of_lt q]; have := div_gap ha (x:=x) (y:=x+d) (by omega); omega
  · have hmod : (x+d)%p=x+d-p := by rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; have := div_gap ha (x:=x+d-p) (y:=x) (by dsimp [p] at *; omega); omega

/-- Every reachable earlier full block in the same cycle gives a legal option. -/
theorem block_option (h : BoundedGaps S a b) {q x v : ℕ} (hx : x<a+b) (hv : v<x/a) :
    ∃ y, Pred S (q*(a+b)+x) y ∧ q*(a+b)+v*a≤y ∧ y<q*(a+b)+v*a+a := by
  have lo := (Nat.le_div_iff_mul_le h.pos).mp (Nat.succ_le_iff.mpr hv)
  rw [Nat.succ_mul] at lo
  exact h.reach (by omega) (by omega)

theorem G_mex (h : BoundedGaps S a b) (n : ℕ) : IsMex (OptionValue S (G a b) n) (G a b n) := by
  constructor
  · rintro ⟨i,⟨hi,hs⟩,he⟩
    obtain ⟨hl,hu⟩ := h.bounds _ hs
    have ha := h.pos
    have hz : n-i<a+b := by omega
    have hn := G_ne (b:=b) (n:=i) (z:=n-i) ha (by simpa [Nat.mod_eq_of_lt hz] using hl) (by simpa [Nat.mod_eq_of_lt hz] using hu)
    rw [Nat.add_sub_of_le hi.le] at hn; exact hn he.symm
  · intro v hv
    let p := a+b
    let x := n%p
    let q := n/p
    have hp : 0<p := by dsimp [p]; have := h.pos; omega
    have hx : x<p := Nat.mod_lt _ hp
    have hn : q*p+x=n := Nat.div_add_mod' n p
    obtain ⟨y,hy,hl,hu⟩ := block_option (q:=q) (x:=x) h hx hv
    change Pred S (q*p+x) y at hy
    rw [hn] at hy
    refine ⟨y,hy,?_⟩
    change v<x/a at hv
    have h₁ := (Nat.le_div_iff_mul_le h.pos).mp (Nat.succ_le_iff.mpr hv)
    rw [Nat.succ_mul] at h₁
    change q*p+v*a≤y at hl
    change y<q*p+v*a+a at hu
    have h₂ : y-q*p < p := by omega
    have yid : q*p+(y-q*p)=y := by change q*p+v*a≤y at hl; omega
    have hyval : y%p=y-q*p := by calc
      y%p = (q*p+(y-q*p))%p := congrArg (·%p) yid.symm
      _ = y-q*p := by rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt h₂]
    change y%p/a=v
    rw [hyval]; apply block_value <;> omega

end PassRigidity
