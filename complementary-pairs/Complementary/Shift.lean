import Complementary.Greedy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Complementary.Offset

/-- Integer offsets at the regular boundary and at the exceptional point when the shift is one. -/
def threshold (u v : ℕ) : ℤ := 3 - u - 2*(v:ℤ)
def exceptional (u v : ℕ) : ℤ := 2 - u - 3*(v:ℤ)

private theorem gaps {u v : ℕ} {c : ℤ} {a b : ℕ → ℕ} (hu : 0 < u) (hv : 0 < v)
    (h : Solves u v 1 c (a,b)) {m n : ℕ} (hmn : m < n) : a m + 2 ≤ a n := by
  obtain ⟨_, hb, _, _, _, _, eqn⟩ := h
  have h1 : (b m : ℤ)+1 ≤ b n := by exact_mod_cast hb hmn
  have h2 : (b (m+1) : ℤ)+1 ≤ b (n+1) := by exact_mod_cast hb (Nat.succ_lt_succ hmn)
  have hu' : (1:ℤ) ≤ u := by exact_mod_cast hu
  have hv' : (1:ℤ) ≤ v := by exact_mod_cast hv
  have h₁ := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (u:ℤ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (v:ℤ) by positivity)
  have : (a m : ℤ) + 2 ≤ a n := by linarith [eqn m, eqn n]
  exact_mod_cast this

/-- The second element of the complement determines which offsets are possible. -/
theorem initial_cases {u v : ℕ} {c : ℤ} {a b : ℕ → ℕ} (hu : 0 < u) (hv : 0 < v)
    (h : Solves u v 1 c (a,b)) :
    (b 1 = 2 ∧ threshold u v ≤ c) ∨ (b 1 = 3 ∧ a 0 = 2 ∧ c = exceptional u v) := by
  obtain ⟨ha, hb, ha0, hb0, dis, cov, eqn⟩ := (show Solves u v 1 c (a,b) from h)
  have hb12 := hb (show 0 < 1 by decide)
  have hmin : 2 ≤ a 0 := by have := dis 0 0; omega
  have covered (x : ℕ) (hx : 1 < x) (hxb : x < b 1) : ∃ j, a j = x := by
    rcases cov x (by omega) with hax | ⟨j,hj⟩
    · exact hax
    · cases j with
      | zero => omega
      | succ j => have := hb.monotone (show 1 ≤ j+1 by omega); omega
  have hupper : b 1 ≤ 3 := by
    by_contra! hbig
    obtain ⟨m,hm⟩ := covered 2 (by decide) (by omega)
    obtain ⟨n,hn⟩ := covered 3 (by decide) hbig
    have hmn : m < n := by
      by_contra! hnm
      have := ha.monotone hnm
      omega
    have := gaps hu hv h hmn
    omega
  have eq0 := eqn 0
  simp only [zero_add, hb0, Nat.cast_one, mul_one] at eq0
  rcases (show b 1 = 2 ∨ b 1 = 3 by omega) with htwo | hthree
  · left; refine ⟨htwo, ?_⟩
    have hne := dis 0 1
    have ha3 : 3 ≤ a 0 := by omega
    rw [htwo] at eq0
    dsimp [threshold]
    push_cast at eq0
    linarith
  · right
    obtain ⟨n,hn⟩ := covered 2 (by decide) (by omega)
    have ha2 : a 0 = 2 := by have := ha.monotone (Nat.zero_le n); omega
    refine ⟨hthree, ha2, ?_⟩
    rw [hthree, ha2] at eq0
    dsimp [exceptional]
    push_cast at eq0
    linarith

/-- Insert a new initial value and translate the old range by two. -/
def prepend (z : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => z
  | n+1 => f n + 2

private theorem prepend_increasing {z : ℕ} {f : ℕ → ℕ} (hf : StrictMono f)
    (hz : z < f 0 + 2) : StrictMono (prepend z f) := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero => exact hz
  | succ n =>
    exact Nat.add_lt_add_right (hf (Nat.lt_succ_self n)) 2

/-- Inserting the two missing initial values converts a regular solution to an exceptional one. -/
theorem insert_pair {u v : ℕ} {a b : ℕ → ℕ} (h : Solves u v 1 ((u:ℤ)-v) (a,b)) :
    Solves u v 1 (exceptional u v) (prepend 2 a, prepend 1 b) := by
  obtain ⟨ha,hb,ha0,hb0,dis,cov,eqn⟩ := h
  refine ⟨prepend_increasing ha (by omega), prepend_increasing hb (by omega),
    by exact Nat.zero_lt_succ 1, rfl, ?_, ?_, ?_⟩
  · intro n j
    cases n <;> cases j <;> simp only [prepend]
    · decide
    · rename_i j; have := hb.monotone (Nat.zero_le j); omega
    · omega
    · exact fun he => dis _ _ (Nat.add_right_cancel he)
  · intro x hx
    rcases x with _ | x
    · omega
    cases x with
    | zero => exact Or.inr ⟨0,rfl⟩
    | succ x =>
      cases x with
      | zero => exact Or.inl ⟨0,rfl⟩
      | succ x =>
        rcases cov (x+1) (by omega) with ⟨i,hi⟩ | ⟨i,hi⟩
        · exact Or.inl ⟨i+1, by simp [prepend, hi]⟩
        · exact Or.inr ⟨i+1, by simp [prepend, hi]⟩
  · intro n
    cases n with
    | zero => simp [prepend, hb0, exceptional]; ring
    | succ n =>
      simp only [prepend, Nat.cast_add, Nat.cast_ofNat]
      rw [eqn]
      unfold exceptional
      ring

/-- Remove the initial members of the two sequences and translate the tails back to one. -/
def tail (f : ℕ → ℕ) (n : ℕ) : ℕ := f (n+1) - 2

private theorem tail_increasing {f : ℕ → ℕ} (hf : StrictMono f) (h : 2 ≤ f 1) :
    StrictMono (tail f) := by
  intro m n hmn
  have h₁ := hf.monotone (show 1 ≤ m+1 by omega)
  have h₂ : f (m+1) < f (n+1) := hf (Nat.succ_lt_succ hmn)
  unfold tail
  omega

theorem remove_pair {u v : ℕ} {a b : ℕ → ℕ}
    (h : Solves u v 1 (exceptional u v) (a,b)) (ha0 : a 0 = 2) (hb1 : b 1 = 3) :
    Solves u v 1 ((u:ℤ)-v) (tail a, tail b) := by
  obtain ⟨ha,hb,_,hb0,dis,cov,eqn⟩ := h
  have alo (n : ℕ) : 2 < a (n+1) := ha0 ▸ ha (Nat.succ_pos n)
  have blo (n : ℕ) : 2 < b (n+1) := by
    have := hb.monotone (show 1 ≤ n+1 by omega)
    omega
  refine ⟨tail_increasing ha (alo 0).le, tail_increasing hb (blo 0).le,
    by simpa [tail] using alo 0, by simp [tail, hb1], ?_, ?_, ?_⟩
  · intro i j eq
    have := alo i; have := blo j
    apply dis (i+1) (j+1)
    unfold tail at eq
    omega
  · intro x hx
    rcases cov (x+2) (by omega) with ⟨j,hj⟩ | ⟨j,hj⟩
    · cases j with
      | zero => omega
      | succ j => exact Or.inl ⟨j, by simp [tail,hj]⟩
    · cases j with
      | zero => omega
      | succ j => exact Or.inr ⟨j, by simp [tail,hj]⟩
  · intro n
    simp only [tail, Nat.cast_sub (alo n).le, Nat.cast_sub (blo n).le,
      Nat.cast_sub (blo (n+1)).le, Nat.cast_ofNat]
    rw [eqn]
    unfold exceptional
    ring

private theorem combined_bound {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    2 - (u : ℤ) - v + 1 - (v:ℤ)*1 ≤ (u:ℤ)-v := by
  have hu' : (1 : ℤ) ≤ u := by exact_mod_cast hu
  have hv' : (1 : ℤ) ≤ v := by exact_mod_cast hv
  omega

private theorem exceptional_unique {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    ∃! f, Solves u v 1 (exceptional u v) f := by
  obtain ⟨⟨a,b⟩,h,uniq⟩ := regular_unique hu hv (combined_bound hu hv)
  refine ⟨(prepend 2 a,prepend 1 b), insert_pair h, ?_⟩
  rintro ⟨d,e⟩ hf
  obtain hreg | ⟨he1,hd0,_⟩ := initial_cases hu hv hf
  · obtain ⟨_, hc⟩ := hreg
    have hv' : (1 : ℤ) ≤ v := by exact_mod_cast hv
    dsimp [threshold, exceptional] at hc
    omega
  · have htails := uniq (tail d,tail e) (remove_pair hf hd0 he1)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj htails
    obtain ⟨hd,he,_,he0,_,_,_⟩ := hf
    apply Prod.ext
    · funext n
      cases n with
      | zero => exact hd0
      | succ n =>
        have : d 0 < d (n+1) := hd (Nat.succ_pos n)
        change d (n+1) = d (n+1)-2+2
        omega
    · funext n
      cases n with
      | zero => exact he0
      | succ n =>
        have := he.monotone (show 1 ≤ n+1 by omega)
        change e (n+1) = e (n+1)-2+2
        omega

/-- For shift one the entire set of offsets giving a unique solution is a ray
together with one isolated point. All other offsets have no solution at all. -/
theorem shift_one {u v : ℕ} {c : ℤ} (hu : 0 < u) (hv : 0 < v) :
    ((∃ f, Solves u v 1 c f) ↔ threshold u v ≤ c ∨ c = exceptional u v) ∧
    ((∃! f, Solves u v 1 c f) ↔ threshold u v ≤ c ∨ c = exceptional u v) := by
  have necessary : (∃ f, Solves u v 1 c f) → threshold u v ≤ c ∨ c = exceptional u v := by
    rintro ⟨⟨a,b⟩,h⟩
    obtain h₁ | h₂ := initial_cases hu hv h
    · exact Or.inl h₁.2
    · exact Or.inr h₂.2.2
  have sufficient : threshold u v ≤ c ∨ c = exceptional u v → ∃! f, Solves u v 1 c f := by
    rintro (h | rfl)
    · apply regular_unique hu hv
      unfold threshold at h
      omega
    · exact exceptional_unique hu hv
  exact ⟨⟨necessary, fun h => (sufficient h).exists⟩, ⟨fun h => necessary h.exists, sufficient⟩⟩

end Complementary.Offset
