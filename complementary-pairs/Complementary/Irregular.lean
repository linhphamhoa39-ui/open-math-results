import Complementary

namespace Complementary.Irregular

def bit (n : ℕ) : ℕ :=
  if n%3=0 then 0
  else if n%3=1 then 1-bit (n/3)
  else 1-bit (2*(n/3)+1)
termination_by n
decreasing_by all_goals omega

theorem bit_le (n : ℕ) : bit n ≤ 1 := by
  rw [bit]
  split <;> (try split) <;> omega

@[simp] theorem bit_zero (t : ℕ) : bit (3*t)=0 := by
  rw [bit]
  simp

@[simp] theorem bit_one (t : ℕ) : bit (3*t+1)=1-bit t := by
  rw [bit]
  have h₁ : (3*t+1)%3=1 := by omega
  have h₂ : (3*t+1)/3=t := by omega
  simp [h₁,h₂]

@[simp] theorem bit_two (t : ℕ) : bit (3*t+2)=1-bit (2*t+1) := by
  rw [bit]
  have h₁ : (3*t+2)%3=2 := by omega
  have h₂ : (3*t+2)/3=t := by omega
  simp [h₁,h₂]

def A (n : ℕ) : ℕ := 4*n+2+bit n

def B (m : ℕ) : ℕ :=
  4*(m/3) + if m%3=0 then 1 else if m%3=1 then 3-bit (m/3) else 4

@[simp] theorem B_zero (t : ℕ) : B (3*t)=4*t+1 := by simp [B]
@[simp] theorem B_one (t : ℕ) : B (3*t+1)=4*t+(3-bit t) := by
  unfold B
  rw [show (3*t+1)%3=1 by omega, show (3*t+1)/3=t by omega]; simp
@[simp] theorem B_two (t : ℕ) : B (3*t+2)=4*t+4 := by
  unfold B
  rw [show (3*t+2)%3=2 by omega, show (3*t+2)/3=t by omega]; simp

theorem equation (n : ℕ) : A n = B n + B (2*n) := by
  let t := n/3
  have hu := bit_le t
  have hv := bit_le (2*t+1)
  rcases (show n=3*t ∨ n=3*t+1 ∨ n=3*t+2 by dsimp [t]; omega) with hn|hn|hn
  · rw [hn, show 2*(3*t)=3*(2*t) by omega]; simp [A]; omega
  · rw [hn, show 2*(3*t+1)=3*(2*t)+2 by omega]; simp [A]; omega
  · rw [hn, show 2*(3*t+2)=3*(2*t+1)+1 by omega]; simp [A]; omega

theorem isSolution : Solution 1 2 A B := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m hnm
    have := bit_le n
    unfold A
    omega
  · intro i j hij
    have := bit_le (i/3)
    have := bit_le (j/3)
    unfold B
    split <;> (try split) <;> (try split) <;> (try split) <;> omega
  · unfold A; omega
  · decide
  · intro i j
    have := bit_le i
    have := bit_le (j/3)
    unfold A B
    by_cases h : i=j/3
    · rw [h]; split <;> (try split) <;> omega
    · split <;> (try split) <;> omega
  · intro x hx
    let n := (x-1)/4
    have h := bit_le n
    have hx' : 4*n < x ∧ x ≤ 4*n+4 := by dsimp [n]; omega
    by_cases ha : x = 4*n+2+bit n
    · exact Or.inl ⟨n, ha.symm⟩
    · right
      rcases (show x=4*n+1 ∨ x=4*n+(3-bit n) ∨ x=4*n+4 by omega) with h|h|h
      · exact ⟨3*n, (B_zero n).trans h.symm⟩
      · exact ⟨3*n+1, (B_one n).trans h.symm⟩
      · exact ⟨3*n+2, (B_two n).trans h.symm⟩
  · simpa using equation

theorem identified {a b : ℕ → ℕ} (hs : Solution 1 2 a b) : a=A ∧ b=B := unique hs isSolution

theorem lower_iff {a b : ℕ → ℕ} (hs : Solution 1 2 a b) (n : ℕ) :
    b (3*n+1)=4*n+2 ↔ bit n=1 := by
  rw [(identified hs).2, B_one]
  have := bit_le n
  omega

theorem forced_one (t : ℕ) : bit (9*t+1)=1 ∧ bit (9*t+5)=1 := by
  rw [show 9*t+1=3*(3*t)+1 by omega, bit_one, bit_zero]
  rw [show 9*t+5=3*(3*t+1)+2 by omega, bit_two, show 2*(3*t+1)+1=3*(2*t+1) by omega,
    bit_zero]
  decide

theorem small_gap (n : ℕ) : ∃ j, n < j ∧ j ≤ n+5 ∧ bit j=1 := by
  let t := n/9
  have h := forced_one t
  have hs := forced_one (t+1)
  have hn : 9*t ≤ n ∧ n < 9*t+9 := by dsimp [t]; omega
  by_cases h1 : n < 9*t+1
  · exact ⟨_,h1,by omega,h.1⟩
  · by_cases h2 : n < 9*t+5
    · exact ⟨_,h2,by omega,h.2⟩
    · exact ⟨_,by omega,by omega,hs.1⟩

def Consecutive (s : ℕ → Prop) (i j : ℕ) : Prop :=
  s i ∧ s j ∧ i<j ∧ ∀ k, i<k → k<j → ¬s k

private def approximate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, n => if n%3=0 then 0 else if n%3=1 then 1-approximate d (n/3)
      else 1-approximate d (2*(n/3)+1)

private theorem approximate_exact (d n : ℕ) (h : n≤d) : approximate d n = bit n := by
  induction d generalizing n with
  | zero =>
    have : n=0 := by omega
    subst n
    rw [bit]; rfl
  | succ d ih =>
    rw [approximate, bit]
    split
    · rfl
    · split <;> rw [ih _ (by omega)]

private def checkedPair (i j : ℕ) : Bool :=
  approximate i i==1 && approximate j j==1 && i<j &&
    ((List.range (j-i-1)).all fun z => approximate (i+z+1) (i+z+1)==0)

private theorem checkedPair_sound {i j : ℕ} (hc : checkedPair i j) :
    Consecutive (fun n => bit n=1) i j := by
  simp [checkedPair, List.all_eq_true, approximate_exact] at hc
  refine ⟨hc.1.1.1,hc.1.1.2,hc.1.2,?_⟩
  intro k hik hkj
  have hk := hc.2 (k-i-1) (by omega)
  rw [show i+(k-i-1)+1=k by omega] at hk
  omega

theorem gap_values {a b : ℕ → ℕ} (hs : Solution 1 2 a b) (g : ℕ) :
    (∃ i j, Consecutive (fun n => b (3*n+1)=4*n+2) i j ∧ j-i=g) ↔ 1≤g ∧ g≤5 := by
  have heq : (fun n => b (3*n+1)=4*n+2) = (fun n => bit n=1) := by
    funext n
    exact propext (lower_iff hs n)
  rw [heq]
  constructor
  · rintro ⟨i,j,⟨_,_,hij,hno⟩,rfl⟩
    obtain ⟨z,hiz,hz,hbit⟩ := small_gap i
    by_contra bad
    exact hno z hiz (by omega) hbit
  · intro hg
    rcases (show g=1 ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=5 by omega) with h|h|h|h|h <;> subst g
    · exact ⟨13,14,checkedPair_sound (by decide),rfl⟩
    · exact ⟨5,7,checkedPair_sound (by decide),rfl⟩
    · exact ⟨7,10,checkedPair_sound (by decide),rfl⟩
    · exact ⟨1,5,checkedPair_sound (by decide),rfl⟩
    · exact ⟨68,73,checkedPair_sound (by decide),rfl⟩

end Complementary.Irregular
