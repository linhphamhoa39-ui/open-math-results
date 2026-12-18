import Complementary.Irregular
import Mathlib.Analysis.SpecificLimits.Basic

namespace Complementary.Irregular

def weight (j : ℕ) : ℤ := 5*(bit j : ℤ)-2

def score (a s : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => score a s n + weight (a*n+s)

private theorem weight_bound (j : ℕ) : -3 ≤ weight j ∧ weight j ≤ 3 := by
  have := bit_le j
  unfold weight
  omega

private theorem weight_classes (t : ℕ) :
    weight (3*t) = -2 ∧ weight (3*t+1)=1-weight t ∧ weight (3*t+2)=1-weight (2*t+1) := by
  have := bit_le t
  have := bit_le (2*t+1)
  simp [weight]
  omega

private theorem split_three (a s n : ℕ) :
    score a s (3*n) = score (3*a) s n + score (3*a) (a+s) n + score (3*a) (2*a+s) n := by
  induction n with
  | zero => simp [score]
  | succ n ih =>
    rw [show 3*(n+1)=3*n+1+1+1 by omega]
    simp only [score, ih]
    rw [show a*(3*n)+s=3*a*n+s by ring, show a*(3*n+1)+s=3*a*n+(a+s) by ring,
        show a*(3*n+1+1)+s=3*a*n+(2*a+s) by ring]
    ring

private theorem branch_zero (a t n : ℕ) : score (3*a) (3*t) n = -2*(n:ℤ) := by
  induction n with
  | zero => simp [score]
  | succ n ih =>
    rw [score, ih, show 3*a*n+3*t=3*(a*n+t) by ring, (weight_classes _).1]
    push_cast
    ring

private theorem branch_one (a t n : ℕ) : score (3*a) (3*t+1) n = n-score a t n := by
  induction n with
  | zero => simp [score]
  | succ n ih =>
    rw [score, ih, show 3*a*n+(3*t+1)=3*(a*n+t)+1 by ring, (weight_classes _).2.1, score]
    push_cast
    ring

private theorem branch_two (a t n : ℕ) :
    score (3*a) (3*t+2) n = n-score (2*a) (2*t+1) n := by
  induction n with
  | zero => simp [score]
  | succ n ih =>
    rw [score, ih, show 3*a*n+(3*t+2)=3*(a*n+t)+2 by ring, (weight_classes _).2.2, score,
        show 2*(a*n+t)+1=2*a*n+(2*t+1) by ring]
    push_cast
    ring

private theorem residues (a s : ℕ) (ha : a%3 ≠ 0) :
    (s%3=0 ∧ (a+s)%3≠0 ∧ (2*a+s)%3≠0) ∨
    ((a+s)%3=0 ∧ s%3≠0 ∧ (2*a+s)%3≠0) ∨
    ((2*a+s)%3=0 ∧ s%3≠0 ∧ (a+s)%3≠0) := by
  have h₁ := Nat.add_mod a s 3
  have h₂ := Nat.add_mod (2*a) s 3
  rw [Nat.mul_mod 2 a 3] at h₂
  rcases (show a%3=1 ∨ a%3=2 by omega) with h|h <;>
    rcases (show s%3=0 ∨ s%3=1 ∨ s%3=2 by omega) with g|g|g <;>
    simp [h,g] at h₁ h₂ <;> omega

private theorem ternary_block (d a s : ℕ) (ha : a%3 ≠ 0) :
    |score a s (3^d)| ≤ 3*(2:ℤ)^d := by
  induction d generalizing a s with
  | zero =>
    simp only [pow_zero, score, Nat.mul_zero, Nat.zero_add, zero_add, mul_one, abs_le]
    exact weight_bound _
  | succ d ih =>
    let n := 3^d
    let e := 3*(2:ℤ)^d
    have hc (y : ℕ) :
      (y%3=0 → score (3*a) y n = -2*(n:ℤ)) ∧
      (y%3≠0 → (n:ℤ)-e ≤ score (3*a) y n ∧ score (3*a) y n ≤ (n:ℤ)+e) := by
      constructor
      · intro hy
        have z := branch_zero a (y/3) n
        rwa [show 3*(y/3)=y by omega] at z
      · intro hy
        by_cases hr : y%3=1
        · have z := branch_one a (y/3) n
          rw [show 3*(y/3)+1=y by omega] at z
          have hb : -e ≤ score a (y/3) n ∧ score a (y/3) n ≤ e := abs_le.mp (ih _ _ ha)
          omega
        · have z := branch_two a (y/3) n
          rw [show 3*(y/3)+2=y by omega] at z
          have hb : -e ≤ score (2*a) (2*(y/3)+1) n ∧ score (2*a) (2*(y/3)+1) n ≤ e :=
            abs_le.mp (ih _ _ (by omega))
          omega
    have h0 := hc s
    have h1 := hc (a+s)
    have h2 := hc (2*a+s)
    rw [pow_succ, Nat.mul_comm _ 3, split_three, abs_le, pow_succ]
    change -(3*((2:ℤ)^d*2)) ≤ _ ∧ _ ≤ 3*((2:ℤ)^d*2)
    change _ ∧ (s%3≠0 → (↑n-e ≤ score (3*a) s n ∧ score (3*a) s n ≤ ↑n+e)) at h0
    have b : 3*((2:ℤ)^d*2)=2*e := by dsimp [e]; ring
    rw [b]
    change -(2*e) ≤ score (3*a) s n + score (3*a) (a+s) n + score (3*a) (2*a+s) n ∧
      score (3*a) s n + score (3*a) (a+s) n + score (3*a) (2*a+s) n ≤ 2*e
    rcases residues a s ha with ⟨hz,hn₁,hn₂⟩ | ⟨hz,hn₁,hn₂⟩ | ⟨hz,hn₁,hn₂⟩
    · have h := h0.1 hz
      have h' := h1.2 hn₁
      have h'' := h2.2 hn₂
      omega
    · have h := h0.2 hn₁
      have h' := h1.1 hz
      have h'' := h2.2 hn₂
      omega
    · have h := h0.2 hn₁
      have h' := h1.2 hn₂
      have h'' := h2.1 hz
      omega

private theorem score_add (a s m n : ℕ) :
    score a s (m+n) = score a s m + score a (a*m+s) n := by
  induction n with
  | zero => simp [score]
  | succ n ih =>
    rw [show m+(n+1)=(m+n)+1 by omega, score, ih, score,
      show a*(m+n)+s=a*n+(a*m+s) by ring]
    ring

private theorem short_bound (a s n : ℕ) : |score a s n| ≤ 3*(n:ℤ) := by
  induction n with
  | zero => simp [score]
  | succ n ih =>
    rw [score]
    have h := abs_add (score a s n) (weight (a*n+s))
    have h' := abs_le.mpr (weight_bound (a*n+s))
    push_cast
    linarith

private theorem whole_blocks (d j s : ℕ) :
    |score 1 s (3^d*j)| ≤ (j:ℤ)*(3*2^d) := by
  induction j with
  | zero => simp [score]
  | succ j ih =>
    rw [Nat.mul_succ, score_add]
    have hh := ternary_block d 1 (1*(3^d*j)+s) (by decide)
    have h := abs_add (score 1 s (3^d*j)) (score 1 (1*(3^d*j)+s) (3^d))
    push_cast
    linarith

private theorem growth (d : ℕ) : (d+2)*2^d ≤ 2*3^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    calc (d+1+2)*2^(d+1) ≤ 3*((d+2)*2^d) := by rw [pow_succ]; nlinarith [Nat.zero_le (d*2^d)]
         _ ≤ 3*(2*3^d) := Nat.mul_le_mul_left 3 ih
         _ = 2*3^(d+1) := by ring

private theorem small_error (q : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, (q:ℤ) * |score 1 0 n| ≤ (n:ℤ) := by
  let d := 12*q
  let B := 3^d
  have hC : 6*q*2^d ≤ B := by
    have h := growth d
    change 6*q*2^d ≤ 3^d
    have hd : d=12*q := rfl
    nlinarith [Nat.zero_le (2^d)]
  refine ⟨6*q*B, ?_⟩
  intro n hn
  let j := n/B
  let r := n%B
  have hB : 0 < B := pow_pos (by decide) _
  have hr : r < B := Nat.mod_lt n hB
  have hn' : B*j+r=n := Nat.div_add_mod n B
  have hb : B*j ≤ n := by omega
  have hrem : 6*q*r ≤ n := le_trans (Nat.mul_le_mul_left _ hr.le) hn
  have e₁ := whole_blocks d j 0
  have e₂ := short_bound 1 (1*(B*j)+0) r
  have e₃ := abs_add (score 1 0 (B*j)) (score 1 (1*(B*j)+0) r)
  rw [← score_add, hn'] at e₃
  change |score 1 0 (B*j)| ≤ (j:ℤ)*(3*2^d) at e₁
  have err : |score 1 0 n| ≤ (j:ℤ)*(3*2^d)+3*r := by linarith
  have err₂ := mul_le_mul_of_nonneg_left err (show 0 ≤ (2:ℤ)*q by positivity)
  have cost : (6:ℤ)*q*2^d ≤ B := by exact_mod_cast hC
  have budget := mul_le_mul_of_nonneg_left cost (Int.natCast_nonneg j)
  have b₁ : (B:ℤ)*j ≤ n := by exact_mod_cast hb
  have b₂ : (6:ℤ)*q*r ≤ n := by exact_mod_cast hrem
  nlinarith

def lowerCount (b : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun i => b (3*i+1)=4*i+2)).card

private theorem counted_score {a b : ℕ → ℕ} (hs : Solution 1 2 a b) (n : ℕ) :
    score 1 0 n = 5*(lowerCount b n:ℤ)-2*n := by
  induction n with
  | zero => simp [score, lowerCount]
  | succ n ih =>
    rw [score, ih]
    have h := bit_le n
    unfold lowerCount
    simp only [Finset.card_filter, Finset.sum_range_succ, lower_iff hs, weight, one_mul, add_zero,
      Nat.cast_add, Nat.cast_one]
    split <;> omega

/-- Natural density of indices giving the smaller irregular complementary term. -/
theorem density {a b : ℕ → ℕ} (hs : Solution 1 2 a b) :
    Filter.Tendsto (fun n : ℕ => (lowerCount b n : ℝ)/(n:ℝ))
      Filter.atTop (nhds (2/5:ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q,hq⟩ := exists_nat_gt (1/ε)
  obtain ⟨N,hN⟩ := small_error q
  refine ⟨max N 1,?_⟩
  intro n hn
  have hn₀ : 0 < n := by omega
  have hnr : (0:ℝ) < n := by exact_mod_cast hn₀
  have hq₀ : (0:ℝ) < q := lt_trans (by positivity) hq
  have scale : 1 < (q:ℝ)*ε := (div_lt_iff₀ hε).mp hq
  have ed := hN n (by omega)
  rw [counted_score hs] at ed
  have err : (q:ℝ)*|5*(lowerCount b n:ℝ)-2*(n:ℝ)| ≤ n := by exact_mod_cast ed
  rw [Real.dist_eq, show (lowerCount b n : ℝ)/(n:ℝ)-2/5 =
    (5*(lowerCount b n:ℝ)-2*(n:ℝ))/(5*(n:ℝ)) by field_simp; ring, abs_div,
    abs_of_pos (show (0:ℝ)<5*n by positivity), div_lt_iff₀ (show (0:ℝ)<5*n by positivity)]
  apply lt_of_mul_lt_mul_left (a:=(q:ℝ))
  calc (q:ℝ)*|5*(lowerCount b n:ℝ)-2*n| ≤ n := err
       _ < q*(ε*(5*n)) := by nlinarith [mul_lt_mul_of_pos_right scale hnr]
  exact hq₀.le

end Complementary.Irregular
