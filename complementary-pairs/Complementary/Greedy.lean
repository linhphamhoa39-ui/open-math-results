import Complementary.Offset
import Mathlib.Tactic.Linarith

namespace Complementary.Offset

noncomputable section
open Classical

private def value (u v : ℕ) (c : ℤ) (x y : ℕ) : ℤ :=
  (u : ℤ) * x + (v : ℤ) * y + c

/-- At the next possible complementary value, skip it when the known
prefix already forces it to belong to the first sequence. -/
private def greedyB (u v k : ℕ) (c : ℤ) (j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | m+1 =>
    let past (i : Fin (m+1)) := greedyB u v k c i.val
    let z := past ⟨m, by omega⟩ + 1
    if ∃ i : Fin (m+1), ∃ h : i.val+k < m+1,
        value u v c (past i) (past ⟨i.val+k,h⟩) = (z : ℤ)
    then z+1 else z
termination_by j
decreasing_by exact i.isLt

private def Forced (u v k : ℕ) (c : ℤ) (b : ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ i, i+k ≤ m ∧ value u v c (b i) (b (i+k)) = (b m : ℤ)+1

private theorem greedy_step (u v k m : ℕ) (c : ℤ) :
    let b := greedyB u v k c
    b (m+1) = if Forced u v k c b m then b m+2 else b m+1 := by
  dsimp only
  conv_lhs => rw [greedyB]
  congr 1
  apply propext
  constructor
  · rintro ⟨⟨i, hi⟩, hk, h⟩
    change i+k < m+1 at hk
    exact ⟨i, by omega, by simpa using h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨⟨i, by omega⟩, by change i+k<m+1; omega, by simpa using h⟩

private theorem greedy_increasing (u v k : ℕ) (c : ℤ) : StrictMono (greedyB u v k c) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [greedy_step]
  split <;> omega

private theorem term_bound {b : ℕ → ℕ} (hm : StrictMono b) (h0 : b 0 = 1) (i : ℕ) :
    i+1 ≤ b i := by
  induction i with
  | zero => omega
  | succ i ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hm (Nat.lt_succ_self i)))

private theorem earlier_value {u v k : ℕ} {c : ℤ} {b : ℕ → ℕ}
    (hm : StrictMono b) (h0 : b 0 = 1) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hc : 2-(u:ℤ)-v+k-(v:ℤ)*k ≤ c) (i : ℕ) :
    (b (i+k) : ℤ) < value u v c (b i) (b (i+k)) := by
  have hx : (1:ℤ) ≤ b i := by exact_mod_cast (show 1 ≤ b i from by have := term_bound hm h0 i; omega)
  have hy : (k:ℤ)+1 ≤ b (i+k) := by
    exact_mod_cast (show k+1 ≤ b (i+k) from by have := term_bound hm h0 (i+k); omega)
  have hu' : 0 ≤ (u:ℤ) := by positivity
  have hv' : 0 ≤ (v:ℤ)-1 := by omega
  unfold value
  nlinarith [mul_nonneg hu' (sub_nonneg.mpr hx), mul_nonneg hv' (sub_nonneg.mpr hy)]

private theorem separated {u v k : ℕ} {c : ℤ} {b : ℕ → ℕ}
    (hm : StrictMono b) (hu : 1 ≤ u) (hv : 1 ≤ v) {i j : ℕ} (hij : i<j) :
    value u v c (b i) (b (i+k)) + 2 ≤ value u v c (b j) (b (j+k)) := by
  have h₁ : (b i : ℤ)+1 ≤ b j := by exact_mod_cast (show b i+1 ≤ b j from hm hij)
  have h₂ : (b (i+k) : ℤ)+1 ≤ b (j+k) := by
    exact_mod_cast (show b (i+k)+1 ≤ b (j+k) from hm (by omega))
  have hu' : (1:ℤ) ≤ u := by exact_mod_cast hu
  have hv' : (1:ℤ) ≤ v := by exact_mod_cast hv
  unfold value
  nlinarith [mul_le_mul_of_nonneg_left h₁ (show (0:ℤ)≤u by positivity),
             mul_le_mul_of_nonneg_left h₂ (show (0:ℤ)≤v by positivity)]

private theorem greedy_exists {u v k : ℕ} {c : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hc : 2-(u:ℤ)-v+k-(v:ℤ)*k ≤ c) : ∃ f, Solves u v k c f := by
  let b := greedyB u v k c
  let a := fun i => (value u v c (b i) (b (i+k))).toNat
  have hm : StrictMono b := greedy_increasing u v k c
  have h0 : b 0=1 := by unfold b; rw [greedyB]
  have hbefore (i : ℕ) := earlier_value hm h0 hu hv hc i
  have hcast (i : ℕ) : (a i : ℤ) = value u v c (b i) (b (i+k)) := by
    apply Int.toNat_of_nonneg
    have := hbefore i
    omega
  have hsmall (i : ℕ) : b (i+k) < a i := by
    have := hbefore i
    rw [← hcast] at this
    exact_mod_cast this
  have hgap {i j : ℕ} (hij : i<j) : a i+2 ≤ a j := by
    have ht := separated (c:=c) (k:=k) hm hu hv hij
    rw [← hcast, ← hcast] at ht
    exact_mod_cast ht
  have hforced (m : ℕ) : Forced u v k c b m ↔ ∃ i, i+k≤m ∧ a i=b m+1 := by
    unfold Forced
    simp_rw [← hcast]
    constructor <;> rintro ⟨i, hi, he⟩ <;> exact ⟨i,hi,by omega⟩
  have step (m : ℕ) : b (m+1) = if Forced u v k c b m then b m+2 else b m+1 :=
    greedy_step u v k m c
  refine ⟨(a,b), ?_, hm, ?_, h0, ?_, ?_, hcast⟩
  · intro i j hij; have := hgap hij; omega
  · have := hsmall 0; omega
  · intro i j eq
    have hbelow : b (i+k) < b j := eq ▸ hsmall i
    have hind : i+k<j := hm.lt_iff_lt.mp hbelow
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    have hst := step m
    by_cases hf : Forced u v k c b m
    · rw [if_pos hf] at hst
      have hi : a i = b m+2 := eq.trans hst
      obtain ⟨l,_,hl⟩ := (hforced m).mp hf
      rcases Nat.lt_trichotomy l i with h|h|h
      · have := hgap h; omega
      · subst l; omega
      · have := hgap h; omega
    · rw [if_neg hf] at hst
      exact hf ((hforced m).mpr ⟨i, by omega, eq.trans hst⟩)
  · have covered (m : ℕ) : ∀ x, 0<x → x≤b m →
          (∃ i,a i=x) ∨ (∃ j,b j=x) := by
      induction m with
      | zero =>
        intro x hx hle
        exact Or.inr ⟨0, by omega⟩
      | succ m ih =>
        intro x hx hle
        by_cases h : x≤b m
        · exact ih x hx h
        by_cases he : b (m+1)=x
        · exact Or.inr ⟨m+1, he⟩
        have hs := step m
        by_cases hf : Forced u v k c b m
        · rw [if_pos hf] at hs
          obtain ⟨i,_,hh⟩ := (hforced m).mp hf
          exact Or.inl ⟨i, by omega⟩
        · rw [if_neg hf] at hs
          omega
    intro x hx
    exact covered x x hx (by have := term_bound hm h0 x; omega)

/-- At and above the proposed threshold, the equation has precisely one
ordered complementary pair for every allowed advance. -/
theorem regular_unique {u v k : ℕ} {c : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hc : 2-(u:ℤ)-v+k-(v:ℤ)*k ≤ c) : ∃! f, Solves u v k c f := by
  obtain ⟨⟨a,b⟩, hx⟩ := greedy_exists hu hv hc
  refine ⟨(a,b),hx,?_⟩
  rintro ⟨p,d⟩ hy
  obtain ⟨_, hm, _, h0, dis, cov, eq⟩ := hy
  obtain ⟨_, hm', _, h0', dis', cov', eq'⟩ := hx
  have pos (i : ℕ) : 0<d i := by have := term_bound hm h0 i; omega
  have pos' (i : ℕ) : 0<b i := by have := term_bound hm' h0' i; omega
  have pre (i : ℕ) : d (i+k)<p i := by
    have h := earlier_value hm h0 hu hv hc i
    change (d (i+k):ℤ)< (u:ℤ)*d i+(v:ℤ)*d (i+k)+c at h
    rw [← eq i] at h
    exact_mod_cast h
  have pre' (i : ℕ) : b (i+k)<a i := by
    have h := earlier_value hm' h0' hu hv hc i
    change (b (i+k):ℤ)< (u:ℤ)*b i+(v:ℤ)*b (i+k)+c at h
    rw [← eq' i] at h
    exact_mod_cast h
  have hp : p=a ∧ d=b := by
    apply Complementary.determined_by_smaller hm hm' pos pos' dis dis' cov cov'
    intro x earlier i
    constructor
    · rintro rfl
      have hi := pre i
      have h := lt_of_le_of_lt (hm.monotone (Nat.le_add_right i k)) hi
      have h₁ := (earlier _ h i).mp rfl
      have h₂ := (earlier _ hi (i+k)).mp rfl
      have e := eq' i
      rw [h₁,h₂,←eq i] at e
      exact_mod_cast e
    · rintro rfl
      have hi := pre' i
      have h := lt_of_le_of_lt (hm'.monotone (Nat.le_add_right i k)) hi
      have h₁ := (earlier _ h i).mpr rfl
      have h₂ := (earlier _ hi (i+k)).mpr rfl
      have e := eq i
      rw [h₁,h₂,←eq' i] at e
      exact_mod_cast e
  exact Prod.ext hp.1 hp.2

end
end Complementary.Offset
