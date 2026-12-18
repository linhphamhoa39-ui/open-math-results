import Mathlib.Order.Monotone.Basic

namespace Complementary

private theorem index_aligned {b d : ℕ → ℕ} (hb : StrictMono b) (hd : StrictMono d)
    {x j l : ℕ} (hj : b j = x) (hl : d l = x)
    (earlier : ∀ z < x, ∀ i, b i = z ↔ d i = z) : j = l := by
  rcases Nat.lt_trichotomy j l with h | h | h
  · have hlt : d j < x := hl ▸ hd h
    have he := (earlier _ hlt j).2 rfl
    omega
  · exact h
  · have hlt : b l < x := hj ▸ hb h
    have he := (earlier _ hlt l).1 rfl
    omega

/-- Equality of two ordered partitions follows by induction on the value.
At stage x only membership and indices in the second sequence below x may be assumed. -/
theorem determined_by_smaller {a b c d : ℕ → ℕ} (hb : StrictMono b) (hd : StrictMono d)
    (pb : ∀ i, 0 < b i) (pd : ∀ i, 0 < d i)
    (hdis : ∀ n i, a n ≠ b i) (hdis' : ∀ n i, c n ≠ d i)
    (hcov : ∀ x, 0 < x → (∃ j, a j = x) ∨ (∃ j, b j = x))
    (hcov' : ∀ x, 0 < x → (∃ j, c j = x) ∨ (∃ j, d j = x))
    (step : ∀ x, (∀ z < x, ∀ i, b i = z ↔ d i = z) → ∀ i, a i = x ↔ c i = x) :
    a = c ∧ b = d := by
  have both (x : ℕ) : (∀ i, a i = x ↔ c i = x) ∧ (∀ i, b i = x ↔ d i = x) := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      have earlier (z : ℕ) (hz : z < x) : ∀ i, b i = z ↔ d i = z := (ih z hz).2
      have af := step x earlier
      refine ⟨af, fun i => ⟨?_, ?_⟩⟩
      · intro hi
        obtain ⟨j, hj⟩ | ⟨j, hj⟩ := hcov' x (hi ▸ pb i)
        · exact False.elim (hdis j i (((af j).2 hj).trans hi.symm))
        · exact (index_aligned hb hd hi hj earlier).symm ▸ hj
      · intro hi
        obtain ⟨j, hj⟩ | ⟨j, hj⟩ := hcov x (hi ▸ pd i)
        · exact False.elim (hdis' j i (((af j).1 hj).trans hi.symm))
        · exact index_aligned hb hd hj hi earlier ▸ hj
  exact ⟨funext fun i => ((both (a i)).1 i).1 rfl |>.symm,
         funext fun i => ((both (b i)).2 i).1 rfl |>.symm⟩

end Complementary
