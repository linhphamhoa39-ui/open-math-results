import Complementary

namespace Complementary

private theorem first_blocks (h k r t : ℕ) :
    first h k (r+(k+1)*t) =
      first h k r + ((k+1)*(h*(k+1)+1))*t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ (k+1), ← Nat.add_assoc, first_period, ih]
    ring

private theorem initial_residue_lt {h k r : ℕ} (hh : 2 ≤ h) (hk : 2 ≤ k) (hr : r < k+1) :
    first h k r < (k+1)*(h*(k+1)+1) := by
  have hproduct := Nat.mul_le_mul hh (show 3 ≤ k+1 by omega)
  have hbound := digit_le (k+1) r
  calc
    first h k r < (h*(k+1)+1)*(r+1) := by
      rw [Nat.mul_add]; simp only [Nat.mul_one, first]; omega
    _ ≤ (h*(k+1)+1)*(k+1) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := Nat.mul_comm _ _

/-- Corrected residue description for every solution of Conjecture 6. -/
theorem corrected_residues {h k : ℕ} (hh : 2 ≤ h) (hk : 2 ≤ k)
    {a b : ℕ → ℕ} (hab : Solution h k a b) (x : ℕ) :
    (∃ n, a n = x) ↔
      ∃ r < k+1, x % ((k+1)*(h*(k+1)+1)) = a r := by
  obtain ⟨rfl,rfl⟩ := (classification hh hk).mp hab
  let q := k+1
  let m := (k+1)*(h*(k+1)+1)
  constructor
  · rintro ⟨n,rfl⟩
    have hr := Nat.mod_lt n (Nat.succ_pos k)
    refine ⟨n%q, hr, ?_⟩
    have hn : n=n%q+q*(n/q) := (Nat.mod_add_div n q).symm
    change first h k n % m = first h k (n%q)
    conv_lhs => rw [hn, first_blocks]
    exact (Nat.add_mul_mod_self_left _ _ _).trans
      (Nat.mod_eq_of_lt (initial_residue_lt hh hk hr))
  · rintro ⟨r,_,hr⟩
    refine ⟨r+q*(x/m), ?_⟩
    rw [first_blocks, ← hr]
    exact Nat.mod_add_div x m

/-- Initial values and the first recurrence of Conjecture 6. -/
theorem first_assertions {h k : ℕ} (hh : 2 ≤ h) (hk : 2 ≤ k)
    {a b : ℕ → ℕ} (hab : Solution h k a b) :
    a 0 = 2 ∧ (∀ r, 1 ≤ r → r ≤ k → a r = r*h*(k+1)+r+3) ∧
      ∀ n, a (n+k+2) + a n = a (n+k+1) + a (n+1) := by
  obtain ⟨rfl,rfl⟩ := (classification hh hk).mp hab
  refine ⟨by simp [first,digit], ?_, first_recurrence _ _⟩
  intro r hr hr'
  unfold first digit
  rw [Nat.mod_eq_of_lt (by omega : r < k+1), if_neg (by omega)]
  ring

/-- The first differences of the complementary sequence repeat with the corrected lag. -/
theorem corrected_second_recurrence {h k : ℕ} (hh : 2 ≤ h) (hk : 2 ≤ k)
    {a b : ℕ → ℕ} (hab : Solution h k a b) (n : ℕ) :
    let lag := h*(k+1)*(k+1)
    b (n+lag+1) - b (n+lag) = b (n+1) - b n := by
  obtain ⟨rfl,rfl⟩ := (classification hh hk).mp hab
  dsimp only
  rw [show n+h*(k+1)*(k+1)+1=n+1+h*(k+1)*(k+1) by omega,
    second_period hh, second_period hh]
  omega

end Complementary
