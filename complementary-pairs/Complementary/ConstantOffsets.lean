import Complementary
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

namespace Complementary.ConstantOffsets

/-- The ordered complementary partition with the sampled indices of equation (11). -/
def Solves (c : ℕ) (a b : ℕ → ℕ) : Prop :=
  StrictMono a ∧ StrictMono b ∧ 0 < a 0 ∧ b 0 = 1 ∧
    (∀ i j, a i ≠ b j) ∧
    (∀ x, 0 < x → (∃ i, a i = x) ∨ (∃ j, b j = x)) ∧
    ∀ n, a n = b (2*n) + b (4*n) + c

theorem unique {c : ℕ} {a b d e : ℕ → ℕ} (s : Solves c a b) (t : Solves c d e) :
    a = d ∧ b = e := by
  obtain ⟨_,hb,_,hb0,dis,cov,eqn⟩ := s
  obtain ⟨_,he,_,he0,dis',cov',eqn'⟩ := t
  have pb (j : ℕ) : 0 < b j := by have := hb.monotone (Nat.zero_le j); omega
  have pe (j : ℕ) : 0 < e j := by have := he.monotone (Nat.zero_le j); omega
  apply determined_by_smaller hb he pb pe dis dis' cov cov'
  intro x earlier i
  have h := eqn i
  have h' := eqn' i
  constructor
  · intro hi
    have h2 : b (2*i)<x := by have := pb (4*i); omega
    have h4 : b (4*i)<x := by have := pb (2*i); omega
    have := (earlier _ h2 _).1 rfl
    have := (earlier _ h4 _).1 rfl
    omega
  · intro hi
    have h2 : e (2*i)<x := by have := pe (4*i); omega
    have h4 : e (4*i)<x := by have := pe (2*i); omega
    have := (earlier _ h2 _).2 rfl
    have := (earlier _ h4 _).2 rfl
    omega

def place (c t : ℕ) : ℕ := if c=5 then (if t%3=0 then 7 else 6) else c+2

def firstTerm (c n : ℕ) : ℕ := 7*n + place c n

def secondTerm (c j : ℕ) : ℕ :=
  7*(j/6) + j%6+1 + if place c (j/6) ≤ j%6+1 then 1 else 0

private theorem second_step (c j : ℕ) : secondTerm c (j+18) = secondTerm c j+21 := by
  have hq : (j+18)/6=j/6+3 := by omega
  have hr : (j+18)%6=j%6 := by omega
  simp only [secondTerm, hq, hr, place, Nat.add_mod_right]
  omega

private theorem equation {c : ℕ} (hc : c=2 ∨ c=3 ∨ c=5) (n : ℕ) :
    firstTerm c n = secondTerm c (2*n) + secondTerm c (4*n) + c := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 9
    · have base : ∀ i : Fin 9, firstTerm c i = secondTerm c (2*i) + secondTerm c (4*i) + c := by
        rcases hc with rfl|rfl|rfl <;> decide
      exact base ⟨n,hn⟩
    · let m := n-9
      have hm : n=m+9 := by dsimp [m]; omega
      have step := ih m (by omega)
      have ha : firstTerm c n = firstTerm c m+63 := by
        have hr : n%3=m%3 := by omega
        simp only [firstTerm, place, hr]
        omega
      rw [ha, show 2*n=2*m+18 by omega, show 4*n=4*m+18+18 by omega]
      rw [second_step, second_step, second_step]
      omega

/-- Each consecutive block of seven positive integers omits one designated position. -/
theorem explicit {c : ℕ} (hc : c=2 ∨ c=3 ∨ c=5) :
    Solves c (firstTerm c) (secondTerm c) := by
  have bounds (t : ℕ) : 2 ≤ place c t ∧ place c t ≤ 7 := by
    rcases hc with rfl|rfl|rfl <;> simp [place]
    split <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m n h
    have := bounds m; have := bounds n; unfold firstTerm; omega
  · apply strictMono_nat_of_lt_succ
    intro j
    unfold secondTerm
    by_cases he : j/6=(j+1)/6
    · rw [← he]
      split <;> split <;> omega
    · split <;> split <;> omega
  · have := bounds 0; unfold firstTerm; omega
  · have := bounds 0; simp [secondTerm, show ¬ place c 0 ≤ 1 by omega]
  · intro n j
    have := bounds n
    have := bounds (j/6)
    unfold firstTerm secondTerm
    by_cases he : j/6=n
    · rw [he]; split <;> omega
    · split <;> omega
  · intro x hx
    let t := (x-1)/7
    let p := (x-1)%7+1
    have decomp : x=7*t+p := by dsimp [t,p]; omega
    have hp : 1 ≤ p ∧ p ≤ 7 := by dsimp [p]; omega
    have hpos := bounds t
    by_cases he : p=place c t
    · exact Or.inl ⟨t, by unfold firstTerm; omega⟩
    · by_cases hlow : p<place c t
      · refine Or.inr ⟨6*t+(p-1), ?_⟩
        have h1 : (6*t+(p-1))/6=t := by omega
        have h2 : (6*t+(p-1))%6=p-1 := by omega
        rw [secondTerm,h1,h2,if_neg (by omega)]
        omega
      · refine Or.inr ⟨6*t+(p-2), ?_⟩
        have h1 : (6*t+(p-2))/6=t := by omega
        have h2 : (6*t+(p-2))%6=p-2 := by omega
        rw [secondTerm,h1,h2,if_pos (by omega)]
        omega
  · exact equation hc

theorem classification {c : ℕ} {a b : ℕ → ℕ} (hc : c=2 ∨ c=3 ∨ c=5) :
    Solves c a b ↔ a=firstTerm c ∧ b=secondTerm c := by
  constructor
  · exact fun h => unique h (explicit hc)
  · rintro ⟨rfl,rfl⟩
    exact explicit hc

/-- The three differences in Conjectures 14, 15 and 16, in the paper's order. -/
theorem conjectures_14_15_16 {a b a₂ b₂ a₃ b₃ a₅ b₅ : ℕ → ℕ}
    (h₀ : Solves 0 a b) (h₂ : Solves 2 a₂ b₂) (h₃ : Solves 3 a₃ b₃)
    (h₅ : Solves 5 a₅ b₅) (n : ℕ) :
    a₂ n - a n = (if n%3=0 then 2 else 1) ∧
    a₃ n - a n = (if n%3=0 then 3 else 2) ∧
    a₅ n - a n = (if n%3=0 then 5 else 3) := by
  have h₀' : Complementary.Solution 2 2 a b := by simpa [Solves, Solution] using h₀
  obtain ⟨rfl,rfl⟩ := (Complementary.classification (by decide : 2 ≤ 2) (by decide)).mp h₀'
  obtain ⟨rfl,rfl⟩ := (classification (Or.inl rfl)).mp h₂
  obtain ⟨rfl,rfl⟩ := (classification (Or.inr (Or.inl rfl))).mp h₃
  obtain ⟨rfl,rfl⟩ := (classification (Or.inr (Or.inr rfl))).mp h₅
  by_cases h : n%3=0 <;> simp [first, digit, firstTerm, place, h]

private def shiftB (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => b j+1

private theorem initial {a b : ℕ → ℕ} {c : ℕ} (h : Solves c a b) :
    a 0=c+2 := by
  have eqn := h.2.2.2.2.2.2 0
  have hb := h.2.2.2.1
  simp [hb] at eqn
  omega

private theorem bpos {a b : ℕ → ℕ} {c : ℕ} (h : Solves c a b) (j : ℕ) : 0<b j := by
  have := h.2.1.monotone (Nat.zero_le j)
  have := h.2.2.2.1
  omega

private theorem shifted_complement {a b d e : ℕ → ℕ} {c : ℕ}
    (s : Solves c a b) (t : Solves (c+1) d e) (hd : ∀ i, d i = a i+1) :
    e=shiftB b := by
  have hm : StrictMono (shiftB b) := by
    apply strictMono_nat_of_lt_succ
    intro j
    cases j with
    | zero => have := bpos s 0; change 1 < b 0+1; omega
    | succ j => exact Nat.add_lt_add_right (s.2.1 (Nat.lt_succ_self j)) _
  have hpos (j : ℕ) : 0 < shiftB b j := by cases j <;> simp [shiftB]
  have hdis (i j) : d i ≠ shiftB b j := by
    rw [hd]
    cases j with
    | zero => have := s.1.monotone (Nat.zero_le i); have := initial s; simp [shiftB]; omega
    | succ j => exact fun h => s.2.2.2.2.1 i j (Nat.add_right_cancel h)
  have hcov (x : ℕ) (hx : 0<x) : (∃ j,d j=x) ∨ (∃ j,shiftB b j=x) := by
    by_cases h : x=1
    · exact Or.inr ⟨0,h.symm⟩
    rcases s.2.2.2.2.2.1 (x-1) (by omega) with ⟨i,hi⟩ | ⟨j,hj⟩
    · exact Or.inl ⟨i,by rw [hd,hi]; omega⟩
    · exact Or.inr ⟨j+1,by simp [shiftB,hj]; omega⟩
  exact (determined_by_smaller t.2.1 hm (bpos t) hpos t.2.2.2.2.1 hdis
    t.2.2.2.2.2.1 hcov (fun _ _ _ => Iff.rfl)).2

/-- If the first row translates by one, all positive even-indexed gaps of the
second row are one. -/
private theorem even_gap {a b d e : ℕ → ℕ} {c : ℕ} (s : Solves c a b)
    (t : Solves (c+1) d e) (hd : ∀ i, d i=a i+1) (n : ℕ) (hn : 0<n) :
    b (2*n)=b (2*n-1)+1 := by
  have he := shifted_complement s t hd
  have h₂ : e (2*n)=b (2*n-1)+1 := by
    conv_lhs => rw [he, show 2*n = (2*n-1)+1 by omega, shiftB]
  have h₄ : e (4*n)=b (4*n-1)+1 := by
    conv_lhs => rw [he, show 4*n = (4*n-1)+1 by omega, shiftB]
  have ht := t.2.2.2.2.2.2 n
  rw [hd,h₂,h₄,s.2.2.2.2.2.2] at ht
  have := s.2.1 (show 2*n-1<2*n by omega)
  have := s.2.1 (show 4*n-1<4*n by omega)
  omega

private theorem b_lower {a b : ℕ → ℕ} {c : ℕ} (s : Solves c a b) (i : ℕ) :
    i+1 ≤ b i := by
  induction i with
  | zero => exact bpos s 0
  | succ i ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (s.2.1 (Nat.lt_succ_self i)))

/-- All first-sequence holes are at the same parity as their indices under
the hypothesis that the two first rows differ everywhere by one. -/
theorem parity {a b d e : ℕ → ℕ} {c : ℕ} (s : Solves c a b)
    (t : Solves (c+1) d e) (hd : ∀ i,d i=a i+1) (i : ℕ) :
    a i % 2 = i % 2 := by
  classical
  let x := a i
  let j := Nat.find (show ∃ j,x<b j from ⟨x, b_lower s x⟩)
  have above : x<b j := Nat.find_spec (show ∃ j,x<b j from ⟨x,b_lower s x⟩)
  have below (l : ℕ) (hl : l<j) : b l<x := by
    have hn := Nat.find_min (show ∃ j,x<b j from ⟨x,b_lower s x⟩) hl
    have hne := s.2.2.2.2.1 i l
    change x ≠ b l at hne
    omega
  have xmin : 1 < x := by have := initial s; have := s.1.monotone (Nat.zero_le i); dsimp [x]; omega
  have jpos : 0<j := by
    by_contra! h
    have : j=0 := by omega
    rw [this, s.2.2.2.1] at above
    omega
  have parityJ : j%2=1 := by
    by_contra! h
    have he := even_gap s t hd (j/2) (by omega)
    rw [show 2*(j/2)=j by omega] at he
    have := below (j-1) (by omega)
    omega
  let fa := (Finset.range i).image a
  let fb := (Finset.range j).image b
  have dis : Disjoint fa fb := by
    apply Finset.disjoint_left.mpr
    intro z hA hB
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨l,_,hl⟩ := Finset.mem_image.mp hB
    exact s.2.2.2.2.1 k l hl.symm
  have cover : fa ∪ fb = Finset.Icc 1 (x-1) := by
    ext z
    constructor
    · intro hz
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
        have hm := s.1 (Finset.mem_range.mp hk)
        have hp := s.1.monotone (Nat.zero_le k)
        have := initial s
        exact Finset.mem_Icc.mpr (by dsimp [x]; omega)
      · obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hz
        have := below l (Finset.mem_range.mp hl)
        have := bpos s l
        exact Finset.mem_Icc.mpr (by omega)
    · intro hz
      obtain ⟨hp, hx⟩ := Finset.mem_Icc.mp hz
      rcases s.2.2.2.2.2.1 z hp with ⟨k,rfl⟩ | ⟨l,rfl⟩
      · apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (s.1.lt_iff_lt.mp (by dsimp [x] at hx xmin; omega)), rfl⟩
      · apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr (s.2.1.lt_iff_lt.mp (by omega)), rfl⟩
  have count := congrArg Finset.card cover
  rw [Finset.card_union_of_disjoint dis, Nat.card_Icc] at count
  simp only [fa, fb, Finset.card_image_of_injective _ s.1.injective,
    Finset.card_image_of_injective _ s.2.1.injective, Finset.card_range] at count
  change x%2=i%2
  omega

private theorem early_b {a b : ℕ → ℕ} {c : ℕ} (s : Solves c a b) (j : ℕ) (hj : j≤c) :
    b j=j+1 := by
  induction j with
  | zero => exact s.2.2.2.1
  | succ j ih =>
    have prev := ih (by omega)
    rcases s.2.2.2.2.2.1 (j+2) (by omega) with ⟨i,hi⟩ | ⟨l,hl⟩
    · have := s.1.monotone (Nat.zero_le i); have := initial s; omega
    · have hlower := b_lower s l
      have hjl : j<l := s.2.1.lt_iff_lt.mp (by omega)
      have ht : l=j+1 := by
        apply Nat.le_antisymm (by omega)
        exact hjl
      simpa only [ht] using hl

/-- For fixed sample size, every c ≥ 4N gives exactly the same initial row difference. -/
theorem finite_window {a b d e : ℕ → ℕ} {c N : ℕ} (s : Solves c a b)
    (t : Solves (c+1) d e) (hc : 4*N ≤ c) (n : ℕ) (hn : n ≤ N) :
    a n = 6*n+c+2 ∧ d n = a n+1 := by
  have h := s.2.2.2.2.2.2 n
  have h' := t.2.2.2.2.2.2 n
  rw [early_b s (2*n) (by omega), early_b s (4*n) (by omega)] at h
  rw [early_b t (2*n) (by omega), early_b t (4*n) (by omega)] at h'
  omega

/-- The all-index interpretation of Question after Example 11. -/
theorem global_constancy {a b d e : ℕ → ℕ} {c : ℕ}
    (s : Solves c a b) (t : Solves (c+1) d e) :
    (∀ n, d n=a n+1) ↔ c=2 := by
  constructor
  · intro hd
    have p0 := parity s t hd 0
    rw [initial s] at p0
    have p1 := parity s t hd 1
    by_cases h4 : 4≤c
    · have := (finite_window (N:=1) s t h4 1 (by decide)).1
      omega
    · by_contra! hn
      have hc : c=0 := by omega
      subst c
      have h₀ : Complementary.Solution 2 2 a b := by simpa [Solves,Solution] using s
      obtain ⟨rfl,_⟩ := (Complementary.classification (by decide : 2 ≤ 2) (by decide)).mp h₀
      norm_num [first, digit] at p1
  · rintro rfl
    obtain ⟨rfl,rfl⟩ := (classification (Or.inl rfl)).mp s
    obtain ⟨rfl,rfl⟩ := (classification (Or.inr (Or.inl rfl))).mp t
    intro n
    simp [firstTerm,place]

theorem constant_difference {a b d e : ℕ → ℕ} {c : ℕ}
    (s : Solves c a b) (t : Solves (c+1) d e) :
    (∃ z : ℤ, ∀ n, (d n : ℤ) - a n = z) ↔ c=2 := by
  constructor
  · rintro ⟨z,h⟩
    have at_zero := h 0
    rw [initial s, initial t] at at_zero
    apply (global_constancy s t).mp
    intro n
    have := h n
    omega
  · intro hc
    have h := (global_constancy s t).mpr hc
    refine ⟨1, fun n => ?_⟩
    rw [h]
    omega

/-- Prefix construction for the nonnegative offsets, the special case of
the paper's Theorem 1 needed in the finite-window counterexamples. -/
private def gen (c j : ℕ) : ℕ :=
  match j with
  | 0 => 1
  | m+1 =>
    let past (i : Fin (m+1)) := gen c i.val
    let z := past ⟨m, by omega⟩ + 1
    if ∃ i : Fin (m+1), ∃ h : 4*i.val ≤ m,
      past ⟨2*i.val,by omega⟩ + past ⟨4*i.val,by omega⟩ + c = z
    then z+1 else z
termination_by j
decreasing_by exact i.isLt

open Classical in
private theorem gen_step (c m : ℕ) :
    let b := gen c
    b (m+1) = if ∃ i, 4*i≤m ∧ b (2*i)+b (4*i)+c=b m+1 then b m+2 else b m+1 := by
  classical
  dsimp only
  conv_lhs => rw [gen]
  congr 1
  apply propext
  constructor
  · rintro ⟨⟨i,hi⟩,h,eq⟩
    exact ⟨i,h,eq⟩
  · rintro ⟨i,h,eq⟩
    exact ⟨⟨i,by omega⟩,h,eq⟩

theorem existence (c : ℕ) : ∃ a b, Solves c a b := by
  classical
  let b := gen c
  let a := fun i => b (2*i)+b (4*i)+c
  have hb0 : b 0=1 := by unfold b; rw [gen]
  have hb : StrictMono b := by
    apply strictMono_nat_of_lt_succ
    intro j
    change gen c j < gen c (j+1)
    rw [gen_step]
    split <;> omega
  have lower (j : ℕ) : j+1 ≤ b j := by
    induction j with
    | zero => omega
    | succ j ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hb (Nat.lt_succ_self j)))
  have below (i : ℕ) : b (4*i)<a i := by dsimp [a]; have := lower (2*i); omega
  have apart {i j : ℕ} (h : i<j) : a i+2 ≤ a j := by
    have := hb (show 2*i<2*j by omega)
    have := hb (show 4*i<4*j by omega)
    dsimp [a]
    omega
  have step (m : ℕ) : b (m+1)=if ∃ i, 4*i≤m ∧ a i=b m+1 then b m+2 else b m+1 := gen_step c m
  refine ⟨a,b,fun i j h => by have := apart h; omega,hb,by have := below 0; omega,hb0,?_,?_,fun n => rfl⟩
  · intro i j eq
    have hij := hb.lt_iff_lt.mp (eq ▸ below i)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    have h := step m
    split at h
    · rename_i forced
      obtain ⟨l,_,hl⟩ := forced
      have hi : a i = b m+2 := eq.trans h
      rcases Nat.lt_trichotomy i l with hlt|hlt|hlt
      · have := apart hlt; omega
      · subst l; omega
      · have := apart hlt; omega
    · rename_i neg
      exact neg ⟨i,by omega,eq.trans h⟩
  · have covered (m : ℕ) : ∀ x, 0<x → x≤b m → (∃ i,a i=x) ∨ (∃ j,b j=x) := by
      induction m with
      | zero => intro x hx h; exact Or.inr ⟨0,by omega⟩
      | succ m ih =>
        intro x hx h
        by_cases prior : x≤b m
        · exact ih x hx prior
        by_cases endpt : x=b (m+1)
        · exact Or.inr ⟨m+1,endpt.symm⟩
        have step' := step m
        split at step'
        · rename_i forced
          obtain ⟨i,_,hi⟩ := forced
          exact Or.inl ⟨i,by omega⟩
        · omega
    intro x hx
    exact covered x x hx (by have := lower x; omega)

/-- Full solution-set formulation of the infinite-index question after Example 11. -/
theorem constant_offsets_iff (c : ℕ) :
    (∃ a b d e, Solves c a b ∧ Solves (c+1) d e ∧
      ∃ z : ℤ, ∀ n, (d n : ℤ)-a n=z) ↔ c=2 := by
  constructor
  · rintro ⟨a,b,d,e,s,t,h⟩
    exact (constant_difference s t).mp h
  · intro hc
    obtain ⟨a,b,s⟩ := existence c
    obtain ⟨d,e,t⟩ := existence (c+1)
    exact ⟨a,b,d,e,s,t,(constant_difference s t).mpr hc⟩

/-- Explicit inhabited counterexamples to uniqueness of the finite-window
parameter, for arbitrarily large offsets and every fixed window. -/
theorem arbitrarily_large_finite_offsets (N lowerBound : ℕ) :
    ∃ c ≥ lowerBound, c ≠ 2 ∧ ∃ a b d e, Solves c a b ∧ Solves (c+1) d e ∧
      (∀ n ≤ N, d n=a n+1) ∧ ¬ (∀ n, d n=a n+1) := by
  let c := 4*N+lowerBound+3
  obtain ⟨a,b,s⟩ := existence c
  obtain ⟨d,e,t⟩ := existence (c+1)
  have hc : c≠2 := by dsimp [c]; omega
  exact ⟨c, by dsimp [c]; omega, hc, a,b,d,e,s,t,
    fun n hn => (finite_window s t (by dsimp [c]; omega : 4*N≤c) n hn).2,
    fun h => hc ((global_constancy s t).mp h)⟩

end Complementary.ConstantOffsets
