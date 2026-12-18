import ResetThreshold.GapBasic

namespace ResetThreshold.Gap

/-- Condition of Question K.4, with floors cleared. -/
structure Domain (j k t : ℤ) : Prop where
  j_min : 2≤j
  k_min : 2≤k
  t_min : 2*k≤t
  j_tail : 2*(t-k)≤j

/-- An incoming edge. Each ordinary row describes a physical unit step or a terminal
loop. The last row describes the additional incoming edge at one upper state. -/
def Incoming (j k t : ℤ) (c : Bool) (q x : ℤ) : Prop :=
  if c then
    (0≤q ∧ q<j+2*k ∧ q%2=0 ∧ x=q+1) ∨
    (3≤q ∧ q%2=1 ∧ x=q-1) ∨
    (q=j+2*k ∧ q%2=0 ∧ x=q) ∨
    (q<0 ∧ q%2=1 ∧ x=q+1) ∨
    (1-t<q ∧ q<0 ∧ q%2=0 ∧ x=q-1) ∨
    (q=1-t ∧ q%2=0 ∧ x=q) ∨ (q=2*k-1 ∧ x= -1)
  else
    (0<q ∧ q%2=0 ∧ x=q-1) ∨
    (0<q ∧ q<j+2*k ∧ q%2=1 ∧ x=q+1) ∨
    (q=j+2*k ∧ q%2=1 ∧ x=q) ∨
    (q<0 ∧ q%2=0 ∧ x=q+1) ∨
    (1-t<q ∧ q<0 ∧ q%2=1 ∧ x=q-1) ∨
    (q=1-t ∧ q%2=1 ∧ x=q) ∨ (q=2*k ∧ x=0)

set_option maxHeartbeats 3000000 in
theorem incoming_act {j k t x : ℤ} (h : Domain j k t) (hx : inside j k t x) (c : Bool) :
    Incoming j k t c (act j k t c x) x := by
  obtain ⟨hj,hk,ht,hj'⟩ := h
  unfold inside at hx
  by_cases hbot : x=1-t <;> by_cases htop : x=j+2*k <;> cases c <;> simp only [act,Incoming,Bool.false_eq_true,if_false,if_true,min_def,max_def] <;>
    split_ifs <;> first
    | exfalso; omega
    | left; omega
    | right; left; omega
    | right; right; left; omega
    | right; right; right; left; omega
    | right; right; right; right; left; omega
    | right; right; right; right; right; left; omega
    | right; right; right; right; right; right; omega


/-- Lower elapsed-time labels of Zhang's A,U,T,D,T'' corridors and the extra
corridor from exit E5 when j is at least 4(t-k). The larger signed index is first. -/
def Covered (j k t x y d : ℤ) : Prop :=
  (0≤y ∧ y<k ∧ x=2*k-1-y ∧ y+1≤d) ∨
  (1≤ -y ∧ -y≤2*k-2 ∧ x=2*k-1+y ∧ -y≤d) ∨
  (1≤x ∧ x<t ∧ y= -x ∧ x+1≤d) ∨
  (t≤x ∧ x<2*t ∧ y=x+1-2*t ∧ x+1≤d) ∨
  (0≤y ∧ y<t ∧ x=2*t-1-y ∧ 2*t+y≤d) ∨
  (1≤ -x ∧ -x<k ∧ y=1-2*k-x ∧ 2*k-x≤d) ∨
  (x=0 ∧ y=1-2*k ∧ 2*k+2≤d) ∨
  (4*(t-k)≤j ∧ 0≤x-(2*(t-k)+1) ∧ x-(2*(t-k)+1)≤t-2 ∧
      y= -(x-(2*(t-k)+1)+1) ∧ 2*t+2*k+(x-(2*(t-k)+1))≤d) ∨
  (4*(t-k)≤j ∧ t-1≤x-(2*(t-k)+1) ∧ x-(2*(t-k)+1)≤2*t-2 ∧
      y=x-(2*(t-k)+1)-(2*t-2) ∧ 2*t+2*k+(x-(2*(t-k)+1))≤d)

def Good (j k t x y d : ℤ) : Prop :=
  Covered j k t x y d ∨ Covered j k t y x d ∨
    (answer j k t≤d+(j+2*k)-x ∧ answer j k t≤d+(j+2*k)-y)

theorem good_swap {j k t x y d : ℤ} (h : Good j k t x y d) : Good j k t y x d := by
  unfold Good at *; tauto

theorem displacement {j k t x q : ℤ} (hp : Domain j k t) (c : Bool) (h : Incoming j k t c q x) :
    x≤q+1 := by
  obtain ⟨hj,hk,ht,hj'⟩ := hp
  cases c <;> simp only [Incoming,Bool.false_eq_true,if_false,if_true] at h <;> omega

theorem not_at_end {j k t x y d : ℤ} (hp : Domain j k t) (h : Covered j k t x y d) :
    x<j+2*k ∧ y<j+2*k := by
  obtain ⟨hj,hk,ht,hj'⟩ := hp; unfold Covered at h; constructor <;> omega

theorem collision {j k t x y : ℤ} (h : Domain j k t) (hx : inside j k t x) (hy : inside j k t y)
    (hne : x≠y) (c : Bool) (he : act j k t c x=act j k t c y) : Good j k t x y 1 := by
  have h₁ := incoming_act h hx c
  have h₂ := incoming_act h hy c
  rw [he] at h₁; generalize hq : act j k t c y=q at *
  obtain ⟨hj,hk,ht,hj'⟩ := h
  cases c <;> simp only [Incoming,Bool.false_eq_true,if_false,if_true] at h₁ h₂ <;>
    (rcases h₁ with h|h|h|h|h|h|h) <;> (rcases h₂ with h'|h'|h'|h'|h'|h'|h') <;>
    first | exfalso; omega | left; unfold Covered; first | left; omega | right; left; omega
          | right; left; unfold Covered; first | left; omega | right; left; omega

end ResetThreshold.Gap
