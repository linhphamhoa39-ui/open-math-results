import QUniform.Basic
import Mathlib.Data.Int.DivMod
import Mathlib.Tactic.Ring

namespace QUniform

/-- The nonnegative multiples of the signed period q+2. -/
def J (q : ℕ) (z : ℤ) : ℤ :=
  if 0≤z ∧ z % ((q : ℤ)+2)=0 then 1 else 0

/-- The two nonnegative residue classes 0 and q+1 modulo q+2. -/
def I (q : ℕ) (z : ℤ) : ℤ := J q z + J q (z-(q:ℤ)-1)

@[simp] theorem J_neg (q : ℕ) {z : ℤ} (hz : z<0) : J q z=0 := by
  simp [J,show ¬0≤z by omega]

@[simp] theorem I_neg (q : ℕ) {z : ℤ} (hz : z<0) : I q z=0 := by
  simp [I,J_neg q hz,J_neg q (by omega : z-(q:ℤ)-1<0)]

@[simp] theorem J_zero (q : ℕ) : J q 0=1 := by simp [J]
@[simp] theorem I_zero (q : ℕ) : I q 0=1 := by
  rw [I,J_zero,J_neg _ (by omega)]
  rfl

theorem J_period (q : ℕ) {z : ℤ} (hz : 0<z) :
    J q z = J q (z-((q:ℤ)+2)) := by
  by_cases h : z<(q:ℤ)+2
  · simp [J,Int.emod_eq_of_lt hz.le h,show z≠0 by omega,show ¬0≤z-((q:ℤ)+2) by omega]
  · have e : z % ((q:ℤ)+2) = (z-((q:ℤ)+2))%((q:ℤ)+2) := Int.emod_eq_sub_self_emod
    simp only [J,hz.le,show 0≤z-((q:ℤ)+2) by omega,true_and]
    rw [e]

theorem I_at_nat (q n : ℕ) : I q n = J q n + J q ((n:ℤ)+1) := by
  rw [I,J_period q (by omega : 0<(n:ℤ)+1)]
  congr 2
  omega

theorem I_step (q n : ℕ) :
    I q ((n:ℤ)+1) = I q n - J q n + J q ((n:ℤ)-q) := by
  rw [I_at_nat]
  unfold I
  rw [show (n:ℤ)+1-q-1=(n:ℤ)-q by omega]
  ring

theorem J_binary (q : ℕ) (z : ℤ) : J q z=0 ∨ J q z=1 := by
  unfold J
  split <;> simp

theorem I_residues (q : ℕ) (z : ℤ) :
    I q z = if 0≤z ∧ (z%((q:ℤ)+2)=0 ∨ z%((q:ℤ)+2)=(q:ℤ)+1) then 1 else 0 := by
  have hp : 0 < (q:ℤ)+2 := by omega
  by_cases hz : z<0
  · simp [I_neg q hz,show ¬0≤z by omega]
  have hr := Int.emod_nonneg z (by omega : (q:ℤ)+2≠0)
  have hl := Int.emod_lt_of_pos z hp
  have he : (z-(q:ℤ)-1)%((q:ℤ)+2)=(z%((q:ℤ)+2)+1)%((q:ℤ)+2) := by
    rw [show z-(q:ℤ)-1=(z+1)-((q:ℤ)+2) by omega,←Int.emod_eq_sub_self_emod]
    rw [Int.add_emod]
    simp [Int.emod_eq_of_lt (by omega : (0:ℤ)≤1) (by omega : (1:ℤ)<q+2)]
  have ht : (z-(q:ℤ)-1)%((q:ℤ)+2)=0 ↔ z%((q:ℤ)+2)=(q:ℤ)+1 := by
    rw [he]
    by_cases last : z%((q:ℤ)+2)=(q:ℤ)+1
    · simp [last,show (q:ℤ)+1+1=(q:ℤ)+2 by omega]
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
  have hu : z%((q:ℤ)+2)≤z := by
    by_cases small : z<(q:ℤ)+2
    · rw [Int.emod_eq_of_lt (by omega) small]
    · omega
  simp only [I,J,show 0≤z by omega,true_and,ht]
  split_ifs <;> omega

theorem I_binary (q : ℕ) (z : ℤ) : I q z=0 ∨ I q z=1 := by
  rw [I_residues]
  split <;> simp

/-- Exact signed counts for every reachable one-run and zero-run state. -/
theorem imbalance_formulas (q : ℕ) (hq : 2≤q) (n : ℕ) :
    (∀ c, imbalance q (.o c) n =
      (-1 : ℤ)^n * (I q n - I q ((n:ℤ)-c-1))) ∧
    (∀ a : ℕ, 0<a → imbalance q (.z a) n =
      (-1 : ℤ)^n * (J q n - J q ((n:ℤ)-(q*a : ℕ)))) := by
  induction n with
  | zero =>
    constructor
    · intro c
      simp only [imbalance_zero,pow_zero,one_mul,Nat.cast_zero,I_zero]
      rw [I_neg q (by omega)]
      decide
    · intro a ha
      have hqa : 0 < q*a := Nat.mul_pos (by omega) ha
      simp only [imbalance_zero,pow_zero,one_mul,Nat.cast_zero,J_zero]
      rw [J_neg q (by omega)]
      decide
  | succ n ih =>
    obtain ⟨ho,hz⟩ := ih
    constructor
    · intro c
      rw [imbalance_succ,onZero,hz 1 (by decide)]
      cases c with
      | zero =>
        simp only [onOne,Option.map,Option.getD,sub_zero,Nat.mul_one,
          Nat.cast_succ,Nat.cast_zero,sub_zero,add_sub_cancel_right,pow_succ]
        rw [I_step]
        ring
      | succ c =>
        simp only [onOne,Option.map,Option.getD,ho,Nat.mul_one,Nat.cast_succ,pow_succ]
        rw [show (n:ℤ)+1-((c:ℤ)+1)-1=n-c-1 by omega,I_step]
        ring
    · intro a ha
      have hqa : 2≤q*a := le_trans hq (Nat.le_mul_of_pos_right q ha)
      rw [imbalance_succ,onZero,hz (a+1) (by omega)]
      simp only [onOne,if_pos hqa,Option.map,Option.getD,ho,Nat.cast_succ,pow_succ,
        Nat.cast_sub hqa,Nat.cast_ofNat,Nat.mul_add,Nat.mul_one,Nat.cast_add]
      simp only [Nat.cast_zero,zero_add,show (1:ℤ)+1=2 by decide]
      rw [I_at_nat,show (n:ℤ)-((q*a:ℕ)-2)-1 = (n:ℤ)+1-(q*a:ℕ) by omega]
      unfold I
      rw [show (n:ℤ)+1-(q*a:ℕ)-q-1 = (n:ℤ)-((q*a:ℕ)+q) by omega]
      ring

theorem imbalance_o (q : ℕ) (hq : 2≤q) (c n : ℕ) :
    imbalance q (.o c) n = (-1:ℤ)^n*(I q n-I q ((n:ℤ)-c-1)) :=
  (imbalance_formulas q hq n).1 c

theorem imbalance_z (q : ℕ) (hq : 2≤q) (a n : ℕ) (ha : 0<a) :
    imbalance q (.z a) n = (-1:ℤ)^n*(J q n-J q ((n:ℤ)-(q*a:ℕ))) :=
  (imbalance_formulas q hq n).2 a ha

theorem imbalance_unrestricted (q : ℕ) (hq : 2≤q) (n : ℕ) :
    imbalance q (.o n) n = (-1:ℤ)^n * I q n := by
  rw [imbalance_o q hq, I_neg q (by omega : (n:ℤ)-n-1<0),sub_zero]

private theorem signed_diff_bounds (n : ℕ) (x y : ℤ)
    (hx : x=0 ∨ x=1) (hy : y=0 ∨ y=1) :
    -1 ≤ (-1:ℤ)^n*(x-y) ∧ (-1:ℤ)^n*(x-y) ≤ 1 := by
  rcases neg_one_pow_eq_or ℤ n with h|h <;>
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rw [h] <;> decide

/-- Uniform bound for both residual states, including the auxiliary zero state. -/
theorem imbalance_bounds (q : ℕ) (hq : 2≤q) (s : State) (n : ℕ) :
    -1 ≤ imbalance q s n ∧ imbalance q s n ≤ 1 := by
  have zbound (a k : ℕ) (ha : 0<a) :
      -1 ≤ imbalance q (.z a) k ∧ imbalance q (.z a) k ≤ 1 := by
    rw [imbalance_z q hq a k ha]
    exact signed_diff_bounds _ _ _ (J_binary ..) (J_binary ..)
  cases s with
  | o c =>
    rw [imbalance_o q hq]
    exact signed_diff_bounds _ _ _ (I_binary ..) (I_binary ..)
  | z a =>
    cases a with
    | succ a => exact zbound _ _ (by omega)
    | zero =>
      cases n with
      | zero => simp
      | succ n =>
        rw [imbalance_succ]
        simpa [onZero,onOne] using zbound 1 n (by decide)

end QUniform
