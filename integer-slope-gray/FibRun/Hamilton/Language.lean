import FibRun.IrregularEncoding
import Mathlib.Tactic

namespace FibRun.Hamilton
open IrregularDegree RunCount

/-- The leftmost bit of the original padded Fibonacci-run word is the units bit of the
integer used by the BKV order (the order's displayed binary word runs in reverse). -/
def little : List Bool → ℕ
  | [] => 0
  | b::w => (if b then 1 else 0)+2*little w

@[simp] theorem little_append (w v : List Bool) :
    little (w++v) = little w+2^w.length*little v := by
  induction w with
  | nil => simp [little]
  | cons b w ih => simp only [List.cons_append,little,List.length_cons,ih,pow_succ]; ring

@[simp] theorem little_zero (k : ℕ) : little (zeroBits k)=0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,little,ih]

@[simp] theorem little_one (k : ℕ) : little (oneBits k)=2^k-1 := by
  induction k with
  | zero => rfl
  | succ k ih => have := Nat.two_pow_pos k; simp [List.replicate_succ,little,ih,pow_succ]; omega

theorem little_injective {u v : List Bool} (hl : u.length=v.length) (he : little u=little v) : u=v := by
  induction u generalizing v with
  | nil => simpa using hl.symm
  | cons a u ih =>
    cases v with
    | nil => simp at hl
    | cons b v =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at hl
      cases a <;> cases b <;> simp only [little,if_true,Bool.false_eq_true,if_false] at he <;>
        first | exact congrArg (_::·) (ih hl (by omega)) | omega

/-- Integer words of width `m` in BKV's zero-initial sublist, including width zero. -/
def Legal (m : ℕ) (x : ℤ) : Prop := ∃ w : List Bool, Padded w ∧ w.length=m ∧ (little w : ℤ)=x

/-- A word is classified by the width of its leading zero-one factor and its positive run. -/
def ValidKey (m r j : ℕ) : Prop := 0<j ∧ 2*j<r ∧ r≤m

def offset (m r j : ℕ) : ℤ := ((2^j-1)*2^(m-r) : ℕ)

def Fiber (m r j : ℕ) (x : ℤ) : Prop := ∃ y, Legal (m-r) y ∧ x=offset m r j+y

private theorem body_append (rs ss : List (ℕ × ℕ)) : body (rs++ss)=body rs++body ss := by
  induction rs with
  | nil => simp [body]
  | cons r rs ih => obtain ⟨k,e⟩ := r; simp [body,ih,List.append_assoc]

private theorem label_append (p : ℕ) (rs : List (ℕ × ℕ)) (k e : ℕ) :
    label p (rs++[(k,e)])=label p rs++(oneBits (k+1)++zeroBits (k+2+e)) := by
  simp [label,body_append,body,List.append_assoc]

theorem legal_zero (m : ℕ) : Legal m 0 := by
  exact ⟨label m [],valid_label _ _,by simp [label,body],by simp [label,body]⟩

private theorem encode_extension {m r j : ℕ} (h : ValidKey m r j) (p : ℕ) (rs : List (ℕ × ℕ))
    (hl : (label p rs).length=m-r) :
    let w := label p (rs++[(j-1,r-(2*j+1))])
    w.length=m ∧ (little w : ℤ)=offset m r j+(little (label p rs) : ℤ) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  rw [label_append]
  simp only [List.length_append,List.length_replicate,little_append,little_one,little_zero,Nat.mul_zero,Nat.add_zero,hl]
  have hj : j-1+1=j := by omega
  rw [hj]; constructor
  · omega
  · unfold offset; push_cast; ring

theorem legal_of_fiber {m r j : ℕ} {x : ℤ} (h : ValidKey m r j) (hx : Fiber m r j x) : Legal m x := by
  obtain ⟨y,⟨w,hw,hl,hy⟩,he⟩ := hx
  obtain ⟨p,rs,rfl⟩ := exists_label hw
  obtain ⟨h₁,h₂⟩ := encode_extension h p rs hl
  exact ⟨_,valid_label _ _,h₁,by rw [he,←hy]; exact h₂⟩

theorem legal_iff {m : ℕ} {x : ℤ} : Legal m x ↔ x=0 ∨ ∃ r j, ValidKey m r j ∧ Fiber m r j x := by
  refine ⟨?_,?_⟩
  · rintro ⟨w,hw,hl,hx⟩
    obtain ⟨p,rs,rfl⟩ := exists_label hw
    cases rs using List.reverseRecOn with
    | nil => left; simpa [label,body] using hx.symm
    | append_singleton rs ke =>
      obtain ⟨k,e⟩ := ke
      let r := 2*k+3+e
      rw [label_append] at hl
      simp only [List.length_append,List.length_replicate] at hl
      have hk : ValidKey m r (k+1) := by dsimp [ValidKey,r]; omega
      have he := encode_extension hk p rs (by dsimp [r]; omega)
      have he₁ : k+1-1=k := by omega
      have he₂ : r-(2*(k+1)+1)=e := by dsimp [r]; omega
      rw [he₁,he₂] at he
      exact Or.inr ⟨r,k+1,hk,little (label p rs),⟨_,valid_label _ _,by dsimp [r]; omega,rfl⟩,hx.symm.trans he.2⟩
  · rintro (rfl|⟨r,j,h,hx⟩); exact legal_zero m; exact legal_of_fiber h hx

theorem fiber_ne_zero {m r j : ℕ} {x : ℤ} (h : ValidKey m r j) (hx : Fiber m r j x) : x≠0 := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  obtain ⟨y,⟨w,_,_,hy⟩,he⟩ := hx
  have hp : 1<2^j := Nat.one_lt_pow (by omega) (by omega)
  have hp' : 0<(2^j-1)*2^(m-r) := Nat.mul_pos (by omega) (by positivity)
  unfold offset at he; omega

theorem fiber_unique {m r j r' j' : ℕ} {x : ℤ}
    (h : ValidKey m r j) (h' : ValidKey m r' j') (hx : Fiber m r j x) (hx' : Fiber m r' j' x) :
    r=r' ∧ j=j' := by
  obtain ⟨y,⟨w,hw,hl,hy⟩,he⟩ := hx
  obtain ⟨y',⟨w',hw',hl',hy'⟩,he'⟩ := hx'
  obtain ⟨p,rs,rfl⟩ := exists_label hw
  obtain ⟨p',rs',rfl⟩ := exists_label hw'
  have ha := encode_extension h p rs hl
  have hb := encode_extension h' p' rs' hl'
  have eqInt : (little (label p (rs++[(j-1,r-(2*j+1))])) : ℤ)=little (label p' (rs'++[(j'-1,r'-(2*j'+1))])) := by
    rw [ha.2,hb.2,hy,hy',←he,←he']
  have eqn := little_injective (ha.1.trans hb.1.symm) (by exact_mod_cast eqInt)
  have hr := (label_injective eqn).2
  have kl := congrArg List.getLast? hr
  simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or] at kl
  have hk : (j-1,r-(2*j+1))=(j'-1,r'-(2*j'+1)) := Option.some.inj kl
  obtain ⟨h₁,h₂,_⟩ := h; obtain ⟨h₁',h₂',_⟩ := h'
  obtain ⟨h₃,h₄⟩ := Prod.mk.inj hk
  omega

end FibRun.Hamilton
