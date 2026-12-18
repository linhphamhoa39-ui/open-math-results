import Complementary.Rigidity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Complementary

def digit (q n : ℕ) : ℕ := if n % q = 0 then 0 else 1

def first (h k n : ℕ) : ℕ := (h*(k+1)+1)*n + 2 + digit (k+1) n

def skip (e r : ℕ) : ℕ := r + 1 + if 1+e ≤ r then 1 else 0

def second (h k j : ℕ) : ℕ :=
  let g := h*(k+1)
  (g+1)*(j/g) + skip (digit (k+1) (j/g)) (j%g)

theorem digit_le (q n : ℕ) : digit q n ≤ 1 := by
  unfold digit
  split <;> omega

theorem second_block {h k : ℕ} (hh : 2 ≤ h) (t r : ℕ)
    (hr : r < h*(k+1)) :
    second h k (h*(k+1)*t+r) =
      (h*(k+1)+1)*t + skip (digit (k+1) t) r := by
  have hp : 0 < h*(k+1) := Nat.mul_pos (by omega) (by omega)
  simp [second, Nat.mul_add_div hp, Nat.mul_add_mod, Nat.div_eq_of_lt hr,
    Nat.mod_eq_of_lt hr]

theorem second_sample {h k : ℕ} (hh : 2 ≤ h) (n : ℕ) :
    second h k (h*n) = h*n + n/(k+1) + 1 + digit (k+1) n := by
  have hp : 0 < h := by omega
  have hb := Nat.mod_add_div n (k+1)
  have he := digit_le (k+1) (n/(k+1))
  have expand : h*n = h*(n%(k+1)) + h*(k+1)*(n/(k+1)) := by
    calc h*n = h*(n%(k+1) + (k+1)*(n/(k+1))) := congrArg (h*·) hb.symm
         _ = _ := by ring
  simp only [second, Nat.mul_div_mul_left _ _ hp, Nat.mul_mod_mul_left, skip]
  by_cases hn : n % (k+1) = 0
  · simp [hn, digit, Nat.add_mul] at *
    omega
  · have hl := Nat.mul_le_mul_left h (show 1 ≤ n%(k+1) by omega)
    have hskip : 1+digit (k+1) (n/(k+1)) ≤ h*(n%(k+1)) := by omega
    rw [if_pos hskip]
    simp [digit, hn, Nat.add_mul]
    omega

theorem floor_carry (k n : ℕ) :
    n/(k+1) + (k*n)/(k+1) + digit (k+1) n = n ∧
    digit (k+1) (k*n) = digit (k+1) n := by
  let q := k+1
  change n/q + (k*n)/q + digit q n = n ∧ digit q (k*n) = digit q n
  have hq : 0 < q := by dsimp [q]; omega
  have hs : n + k*n = q*n := by dsimp [q]; ring
  have hm := Nat.add_mod_eq_sub (a:=n) (b:=k*n) (c:=q)
  have hd := Nat.add_div (a:=n) (b:=k*n) hq
  rw [hs, Nat.mul_mod_right] at hm
  rw [hs, Nat.mul_div_cancel_left _ hq] at hd
  have hn := Nat.mod_lt n hq
  have hk := Nat.mod_lt (k*n) hq
  unfold digit
  split at hm <;> split at hd <;> split <;> split <;> omega

theorem equation {h k : ℕ} (hh : 2 ≤ h) (n : ℕ) :
    first h k n = second h k (h*n) + second h k (k*h*n) := by
  have hrev : k*h*n=h*(k*n) := by ring
  rw [hrev, second_sample hh, second_sample hh]
  obtain ⟨hc, he⟩ := floor_carry k n
  rw [he]
  unfold first
  have hexpand : (h*(k+1)+1)*n = h*n + h*(k*n) + n := by ring
  omega

private theorem skip_bounds {g e r : ℕ} (hr : r < g) :
    0 < skip e r ∧ skip e r ≤ g+1 ∧ skip e r ≠ 2+e := by
  unfold skip
  split <;> omega

private theorem skip_mono (e : ℕ) : StrictMono (skip e) := by
  intro r s hrs
  unfold skip
  split <;> split <;> omega

private theorem blocks_ordered {l i j x y : ℕ}
    (hij : i < j) (hx : x ≤ l*(i+1)) (hy : l*j < y) : x < y := by
  have := Nat.mul_le_mul_left l (show i+1 ≤ j by omega)
  omega

private theorem first_bounds {h k : ℕ} (hh : 2 ≤ h) (_hk : 2 ≤ k) (n : ℕ) :
    (h*(k+1)+1)*n < first h k n ∧ first h k n ≤ (h*(k+1)+1)*(n+1) := by
  have hsize := Nat.mul_le_mul_right (k+1) hh
  have := digit_le (k+1) n
  simp only [first, Nat.mul_add, Nat.mul_one]
  omega

private theorem second_bounds {h k : ℕ} (hh : 2 ≤ h) (j : ℕ) :
    let g := h*(k+1)
    (g+1)*(j/g) < second h k j ∧ second h k j ≤ (g+1)*(j/g+1) := by
  have hp : 0 < h*(k+1) := Nat.mul_pos (by omega) (by omega)
  have hs := skip_bounds (e:=digit (k+1) (j/(h*(k+1)))) (Nat.mod_lt j hp)
  let g := h*(k+1)
  change (g+1)*(j/g) < (g+1)*(j/g)+skip (digit (k+1) (j/g)) (j%g) ∧
    (g+1)*(j/g)+skip (digit (k+1) (j/g)) (j%g) ≤ (g+1)*(j/g+1)
  rw [Nat.mul_add (g+1) (j/g) 1, Nat.mul_one]
  change 0 < skip (digit (k+1) (j/g)) (j%g) ∧
    skip (digit (k+1) (j/g)) (j%g) ≤ g+1 ∧ _ at hs
  omega

theorem first_increasing {h k : ℕ} (hh : 2 ≤ h) (hk : 2 ≤ k) : StrictMono (first h k) := by
  intro n m hnm
  exact blocks_ordered hnm (first_bounds hh hk n).2 (first_bounds hh hk m).1

theorem second_increasing {h k : ℕ} (hh : 2 ≤ h) : StrictMono (second h k) := by
  intro i j hij
  let g := h*(k+1)
  by_cases hquot : i/g = j/g
  · have hi := Nat.mod_add_div i g
    have hj := Nat.mod_add_div j g
    rw [hquot] at hi
    have hres : i%g < j%g := by omega
    change (g+1)*(i/g) + skip (digit (k+1) (i/g)) (i%g) <
      (g+1)*(j/g) + skip (digit (k+1) (j/g)) (j%g)
    rw [hquot]
    exact Nat.add_lt_add_left (skip_mono _ hres) _
  · have hle := Nat.div_le_div_right (c:=g) (Nat.le_of_lt hij)
    exact blocks_ordered (show i/g < j/g by omega) (second_bounds hh i).2 (second_bounds hh j).1

theorem disjoint {h k : ℕ} (hh : 2 ≤ h) (hk : 2 ≤ k) (n j : ℕ) :
    first h k n ≠ second h k j := by
  let g := h*(k+1)
  by_cases he : n=j/g
  · have hp : 0 < g := Nat.mul_pos (by omega) (by omega)
    have hs := (skip_bounds (e:=digit (k+1) (j/g)) (Nat.mod_lt j hp)).2.2
    change (g+1)*n + 2 + digit (k+1) n ≠ (g+1)*(j/g)+skip (digit (k+1) (j/g)) (j%g)
    rw [he]
    omega
  · rcases Nat.lt_or_gt_of_ne he with hlt | hgt
    · exact Nat.ne_of_lt (blocks_ordered hlt (first_bounds hh hk n).2 (second_bounds hh j).1)
    · exact Nat.ne_of_gt (blocks_ordered hgt (second_bounds hh j).2 (first_bounds hh hk n).1)

theorem cover {h k : ℕ} (hh : 2 ≤ h) (x : ℕ) (hx : 0 < x) :
    (∃ n, first h k n = x) ∨ (∃ j, second h k j = x) := by
  let g := h*(k+1)
  let s := (x-1)/(g+1)
  let r := (x-1)%(g+1)
  have hsize : 0 < g := Nat.mul_pos (by omega) (by omega)
  have hr : r < g+1 := Nat.mod_lt _ (by omega)
  have hrepr : (g+1)*s+r+1 = x := by
    have h := Nat.div_add_mod (x-1) (g+1)
    change (g+1)*((x-1)/(g+1))+(x-1)%(g+1)+1=x
    omega
  let e := digit (k+1) s
  by_cases he : r=1+e
  · left
    refine ⟨s, ?_⟩
    change (g+1)*s + 2 + e = x
    omega
  · right
    by_cases hlt : r < 1+e
    · have he1 : e ≤ 1 := digit_le _ _
      have hg : 2 ≤ g := by
        have ht := Nat.mul_le_mul_left h (show 1 ≤ k+1 by omega)
        simpa [g] using le_trans hh (show h ≤ h*(k+1) by simpa using ht)
      refine ⟨g*s+r, ?_⟩
      rw [second_block hh s r (show r < g by omega)]
      change (g+1)*s+(r+1+if 1+e ≤ r then 1 else 0)=x
      rw [if_neg (by omega)]
      omega
    · refine ⟨g*s+(r-1), ?_⟩
      rw [second_block hh s (r-1) (show r-1 < g by omega)]
      change (g+1)*s+(r-1+1+if 1+e ≤ r-1 then 1 else 0)=x
      rw [if_pos (by omega)]
      omega

def Solution (h k : ℕ) (a b : ℕ → ℕ) : Prop :=
  StrictMono a ∧ StrictMono b ∧ 0 < a 0 ∧ b 0 = 1 ∧
    (∀ n j, a n ≠ b j) ∧
    (∀ x, 0 < x → (∃ n, a n = x) ∨ (∃ j, b j = x)) ∧
    ∀ n, a n = b (h*n) + b (k*h*n)

theorem explicit_solution {h k : ℕ} (hh : 2 ≤ h) (hk : 2 ≤ k) :
    Solution h k (first h k) (second h k) := by
  refine ⟨first_increasing hh hk, second_increasing hh, ?_, ?_, disjoint hh hk,
    cover hh, equation hh⟩
  · simp [first, digit]
  · simp [second, skip, digit]

theorem first_period (h k n : ℕ) :
    first h k (n+(k+1)) = first h k n + (k+1)*(h*(k+1)+1) := by
  simp only [first, digit, Nat.add_mod_right, Nat.mul_add]
  ring

theorem first_recurrence (h k n : ℕ) :
    first h k (n+k+2) + first h k n =
      first h k (n+k+1) + first h k (n+1) := by
  have h1 := first_period h k (n+1)
  have h0 := first_period h k n
  rw [show n+1+(k+1)=n+k+2 by omega] at h1
  rw [show n+(k+1)=n+k+1 by omega] at h0
  omega

theorem second_period {h k : ℕ} (hh : 2 ≤ h) (j : ℕ) :
    second h k (j+h*(k+1)*(k+1)) =
      second h k j + (k+1)*(h*(k+1)+1) := by
  let g := h*(k+1)
  have hp : 0 < g := Nat.mul_pos (by omega) (by omega)
  change (g+1)*((j+g*(k+1))/g) + skip (digit (k+1) ((j+g*(k+1))/g))
    ((j+g*(k+1))%g) =
    (g+1)*(j/g) + skip (digit (k+1) (j/g)) (j%g) + (k+1)*(g+1)
  rw [Nat.add_mul_div_left _ _ hp, Nat.add_mul_mod_self_left]
  simp only [digit, Nat.add_mod_right]
  ring

theorem modulus_counterexample :
    first 3 2 3 % ((2+1)*(2*2+3+1)) ≠ first 3 2 0 ∧
    first 3 2 3 % ((2+1)*(2*2+3+1)) ≠ first 3 2 1 ∧
    first 3 2 3 % ((2+1)*(2*2+3+1)) ≠ first 3 2 2 := by decide

theorem second_recurrence_counterexample :
    let k := 2
    let h := 2
    let m := (k+2)*h*k+h-5
    let n := 19
    second h k n + second h k (n-m-1) ≠ second h k (n-1) + second h k (n-m) := by decide

theorem unique {h k : ℕ} {a b c d : ℕ → ℕ}
    (hab : Solution h k a b) (hcd : Solution h k c d) : a = c ∧ b = d := by
  obtain ⟨_, hb, _, hb0, hdis, hcov, he⟩ := hab
  obtain ⟨_, hd, _, hd0, hdis', hcov', he'⟩ := hcd
  have pb (i : ℕ) : 0 < b i := by have := hb.monotone (Nat.zero_le i); omega
  have pd (i : ℕ) : 0 < d i := by have := hd.monotone (Nat.zero_le i); omega
  apply determined_by_smaller hb hd pb pd hdis hdis' hcov hcov'
  intro x earlier i
  constructor
  · intro hi
    have z1 : b (h*i) < x := by have := he i; have := pb (k*h*i); omega
    have z2 : b (k*h*i) < x := by have := he i; have := pb (h*i); omega
    have u := (earlier _ z1 _).1 rfl
    have v := (earlier _ z2 _).1 rfl
    rw [he', u, v, ← he, hi]
  · intro hi
    have z1 : d (h*i) < x := by have := he' i; have := pd (k*h*i); omega
    have z2 : d (k*h*i) < x := by have := he' i; have := pd (h*i); omega
    have u := (earlier _ z1 _).2 rfl
    have v := (earlier _ z2 _).2 rfl
    rw [he, u, v, ← he', hi]

theorem classification {h k : ℕ} (hh : 2 ≤ h) (hk : 2 ≤ k) {a b : ℕ → ℕ} :
    Solution h k a b ↔ a = first h k ∧ b = second h k := by
  constructor
  · intro hsol
    exact unique hsol (explicit_solution hh hk)
  · rintro ⟨rfl, rfl⟩
    exact explicit_solution hh hk

end Complementary
