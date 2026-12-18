import Complementary.Rigidity
import Mathlib.Tactic.NormNum

namespace Complementary.Offset

/-- Equation (17) together with the ordered positive-integer partition in the source. -/
def Solves (u v k : ℕ) (c : ℤ) (f : (ℕ → ℕ) × (ℕ → ℕ)) : Prop :=
  let (a, b) := f
  StrictMono a ∧ StrictMono b ∧ 0 < a 0 ∧ b 0 = 1 ∧
    (∀ n j, a n ≠ b j) ∧
    (∀ x, 0 < x → (∃ j, a j = x) ∨ (∃ j, b j = x)) ∧
    ∀ n, (a n : ℤ) = (u : ℤ) * b n + (v : ℤ) * b (n+k) + c

def first (n : ℕ) : ℕ := 3*n+2

def second (n : ℕ) : ℕ := n+1+(n+1)/2

/-- The residue class two modulo three and its ordered complement. -/
theorem explicit : Solves 1 1 1 (-2) (first, second) := by
  refine ⟨?_, ?_, by decide, by decide, ?_, ?_, ?_⟩
  · intro m n h; dsimp [first]; omega
  · intro m n h; dsimp [second]; omega
  · intro m n; dsimp [first, second]; omega
  · intro x hx
    by_cases h : x % 3 = 2
    · exact Or.inl ⟨x/3, by dsimp [first]; omega⟩
    · by_cases hz : x % 3 = 0
      · exact Or.inr ⟨2*(x/3)-1, by dsimp [second]; omega⟩
      · exact Or.inr ⟨2*(x/3), by dsimp [second]; omega⟩
  · intro n
    simp only [first, second, Nat.cast_add, Nat.cast_mul, Nat.cast_one, one_mul]
    omega

private theorem initial {a b : ℕ → ℕ} (sol : Solves 1 1 1 (-2) (a,b)) :
    a 0 = 2 ∧ b 1 = 3 := by
  obtain ⟨ha, hb, ha0, hb0, dis, cov, eqn⟩ := sol
  have eq0 := eqn 0
  simp [hb0] at eq0
  have hd := dis 0 0
  have h2 : 2 ≤ a 0 := by omega
  have h3 : 3 ≤ b 1 := by omega
  obtain ⟨j, hj⟩ | ⟨j, hj⟩ := cov 2 (by decide)
  · have := ha.monotone (Nat.zero_le j); omega
  · cases j with
    | zero => omega
    | succ i => have := hb.monotone (show 1 ≤ i+1 by omega); omega

private theorem step {a b d e : ℕ → ℕ} (hf : Solves 1 1 1 (-2) (a,b))
    (hg : Solves 1 1 1 (-2) (d,e)) (x i : ℕ)
    (earlier : ∀ z < x, ∀ j, b j = z → e j = z) (hi : a i = x) : d i = x := by
  obtain ⟨ha, hb1⟩ := initial hf
  obtain ⟨hd, _⟩ := initial hg
  rcases i with _ | i
  · omega
  · obtain ⟨_, hb, _, _, _, _, eqf⟩ := hf
    obtain ⟨_, _, _, _, _, _, eqg⟩ := hg
    have hb3 := hb.monotone (show 1 ≤ i+1 by omega)
    have hmono := hb (show i+1 < i+1+1 by omega)
    have h := eqf (i+1)
    have h' := eqg (i+1)
    simp only [Nat.cast_one, one_mul] at h h'
    have hsmall : b (i+1+1) < x := by omega
    have e1 := earlier _ (lt_trans hmono hsmall) _ rfl
    have e2 := earlier _ hsmall _ rfl
    omega

theorem unique {a b d e : ℕ → ℕ} (hf : Solves 1 1 1 (-2) (a,b))
    (hg : Solves 1 1 1 (-2) (d,e)) : a = d ∧ b = e := by
  obtain ⟨_, hb, _, hb0, dis, cov, _⟩ := (show Solves 1 1 1 (-2) (a,b) from hf)
  obtain ⟨_, he, _, he0, dis', cov', _⟩ := (show Solves 1 1 1 (-2) (d,e) from hg)
  have pb (i : ℕ) : 0 < b i := by have := hb.monotone (Nat.zero_le i); omega
  have pe (i : ℕ) : 0 < e i := by have := he.monotone (Nat.zero_le i); omega
  apply Complementary.determined_by_smaller hb he pb pe dis dis' cov cov'
  intro x earlier i
  exact ⟨step hf hg x i (fun z hz j => (earlier z hz j).1),
         step hg hf x i (fun z hz j => (earlier z hz j).2)⟩

theorem unique_negative : ∃! f, Solves 1 1 1 (-2) f := by
  refine ⟨(first,second), explicit, ?_⟩
  rintro ⟨a,b⟩ hf
  obtain ⟨rfl,rfl⟩ := unique hf explicit
  rfl

/-- The full biconditional printed in Kimberling and Moses, Conjecture 20. -/
def Conjecture20 : Prop :=
  ∀ u v k : ℕ, ∀ c : ℤ, 1 ≤ u → u ≤ v → 1 ≤ k →
    ((∃! f, Solves u v k c f) ↔ 2 - (u : ℤ) - v + k - (v : ℤ)*k ≤ c)

theorem conjecture20_false : ¬ Conjecture20 := by
  intro h
  have := (h 1 1 1 (-2) (by decide) (by decide) (by decide)).mp unique_negative
  norm_num at this

end Complementary.Offset
