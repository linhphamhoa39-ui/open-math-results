import Complementary.Irregular
import Complementary.ConstantOffsets
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Nth
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Complementary.C8

open Irregular (bit bit_le bit_zero bit_one bit_two)
open scoped BigOperators

/-- An eventual period begins at an arbitrary index. -/
def TailPeriod (f : ℕ → ℕ) (p : ℕ) : Prop :=
  ∃ N, ∀ n≥N, f (n+p)=f n

theorem bit_aperiodic (p : ℕ) (hp : 0<p) : ¬ TailPeriod bit p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rintro ⟨N,hN⟩
    by_cases ht : p%3=0
    · let q := p/3
      have he : p=3*q := by dsimp [q]; omega
      apply ih q (by omega) (by omega)
      refine ⟨N,?_⟩
      intro n hn
      have h := hN (3*n+1) (by omega)
      rw [show 3*n+1+p=3*(n+q)+1 by omega, bit_one, bit_one] at h
      have := bit_le n
      have := bit_le (n+q)
      omega
    · let n := 9*N+1
      have ho : bit n=1 := (Irregular.forced_one N).1
      have h₁ := hN n (by dsimp [n]; omega)
      have h₂ := hN (n+p) (by dsimp [n]; omega)
      have hz (m : ℕ) (hm : m%3=0) : bit m=0 :=
        (show m=3*(m/3) by omega) ▸ bit_zero (m/3)
      have hn : n%3=1 := by dsimp [n]; omega
      rcases (show p%3=1 ∨ p%3=2 by omega) with hp'|hp'
      · have h := hz (n+p+p) (by rw [Nat.add_mod (n+p) p, Nat.add_mod n p, hn,hp'])
        omega
      · have h := hz (n+p) (by rw [Nat.add_mod n p, hn,hp'])
        omega

/-- Constant coefficients in a fixed field, with no restriction on the starting index. -/
def EventuallyRecurrent (K : Type*) [Field K] (r : ℕ → ℕ) : Prop :=
  ∃ d : ℕ, 0<d ∧ ∃ c : Fin d → K, ∃ N, ∀ n≥N,
    (r (n+d) : K) = ∑ j : Fin d, c j * (r (n+j) : K)

private theorem periodic_gaps {K : Type*} [Field K] [CharZero K] {r : ℕ → ℕ}
    (hr : StrictMono r) (hb : ∀ n, r (n+1)-r n ≤ 5)
    (rec : EventuallyRecurrent K r) :
    ∃ I J, I<J ∧ ∀ t, r (J+t) = r (I+t)+(r J-r I) := by
  classical
  obtain ⟨d,_,c,N,hrec⟩ := rec
  let g := fun n => r (n+1)-r n
  have castGap (n : ℕ) : (g n : K) = (r (n+1) : K)-(r n : K) :=
    Nat.cast_sub (hr.monotone (by omega))
  have gr (n : ℕ) (hn : N≤n) : (g (n+d) : K) = ∑ j : Fin d, c j * (g (n+j) : K) := by
    rw [castGap, show n+d+1=n+1+d by omega, hrec (n+1) (by omega), hrec n hn,
      ←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [castGap, mul_sub, show n+1+(j:ℕ)=n+(j:ℕ)+1 by omega]
  let st (m : ℕ) (j : Fin d) : Fin 6 := ⟨g (N+m+j), by have := hb (N+m+j); dsimp [g]; omega⟩
  obtain ⟨m,l,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite st
  obtain ⟨i,j,hij,hij'⟩ : ∃ i j, i<j ∧ st i=st j := by
    rcases Nat.lt_or_gt_of_ne hne with h|h
    · exact ⟨m,l,h,he⟩
    · exact ⟨l,m,h,he.symm⟩
  let I := N+i
  let J := N+j
  have base (t : ℕ) (ht : t<d) : g (I+t)=g (J+t) :=
    congrArg Fin.val (congrFun hij' ⟨t,ht⟩)
  have tail (t : ℕ) : g (I+t)=g (J+t) := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases ht : t<d
      · exact base t ht
      · let w := t-d
        have hd : t=w+d := by dsimp [w]; omega
        have eqK : (g (I+t) : K) = (g (J+t) : K) := by
          rw [hd, ←Nat.add_assoc, ←Nat.add_assoc, gr (I+w) (by dsimp [I]; omega),
            gr (J+w) (by dsimp [J]; omega)]
          apply Finset.sum_congr rfl
          intro s _
          rw [Nat.add_assoc I w s, Nat.add_assoc J w s, ih (w+s) (by have := s.isLt; omega)]
        exact_mod_cast eqK
  have hIJ : I<J := by dsimp [I,J]; omega
  refine ⟨I,J,hIJ,?_⟩
  intro t
  induction t with
  | zero => simp; have := hr hIJ; omega
  | succ t ih =>
    have h := tail t
    have h₁ := hr (Nat.lt_succ_self (I+t))
    have h₂ := hr (Nat.lt_succ_self (J+t))
    change r (I+t) < r (I+t+1) at h₁
    change r (J+t) < r (J+t+1) at h₂
    change r (I+t+1)-r (I+t) = r (J+t+1)-r (J+t) at h
    rw [show I+(t+1)=I+t+1 by omega, show J+(t+1)=J+t+1 by omega]
    omega

private theorem enumeration_not_recurrent {K : Type*} [Field K] [CharZero K]
    {r : ℕ → ℕ} (hr : StrictMono r) (hs : ∀ n, (∃ i, r i=n) ↔ bit n=1) :
    ¬ EventuallyRecurrent K r := by
  intro rec
  have hb (n : ℕ) : r (n+1)-r n≤5 := by
    obtain ⟨j,hj,hmax,hb⟩ := Irregular.small_gap (r n)
    obtain ⟨i,rfl⟩ := (hs j).mpr hb
    have hij : n<i := hr.lt_iff_lt.mp hj
    have := hr.monotone (show n+1≤i by omega)
    omega
  obtain ⟨I,J,hIJ,hT⟩ := periodic_gaps hr hb rec
  let P := r J-r I
  have hpos : 0<P := by dsimp [P]; have := hr hIJ; omega
  apply bit_aperiodic P hpos
  refine ⟨r J, ?_⟩
  intro n hn
  have equiv : bit n=1 ↔ bit (n+P)=1 := by
    rw [←hs,←hs]
    constructor
    · rintro ⟨i,hi⟩
      have hl : I≤i := hr.le_iff_le.mp (by have := hr hIJ; omega)
      have he := hT (i-I)
      rw [show I+(i-I)=i by omega,hi] at he
      exact ⟨_,he⟩
    · rintro ⟨i,hi⟩
      have hl : J≤i := hr.le_iff_le.mp (by omega)
      have he := hT (i-J)
      rw [show J+(i-J)=i by omega,hi] at he
      exact ⟨I+(i-J),by dsimp [P] at he; omega⟩
  have := bit_le n
  have := bit_le (n+P)
  omega

def A (n : ℕ) : ℕ := 7*n+3+bit n

def B (j : ℕ) : ℕ := 7*(j/6)+j%6+1 + if j%6 ≥ 2+bit (j/6) then 1 else 0

private theorem B_at (t j : ℕ) (hj : j<6) :
    B (6*t+j) = 7*t+j+1+(if j ≥ 2+bit t then 1 else 0) := by
  simp only [B, show (6*t+j)/6=t by omega, show (6*t+j)%6=j by omega]

private theorem equation (n : ℕ) : A n = B (2*n)+B (4*n)+1 := by
  have b0 (t : ℕ) : B (6*t)=7*t+1 := by simp [B]
  have b2 (t : ℕ) : B (6*t+2)=7*t+4-bit t := by
    rw [B_at _ _ (by decide)]
    have := bit_le t
    split <;> omega
  have b4 (t : ℕ) : B (6*t+4)=7*t+6 := by
    rw [B_at _ _ (by decide),if_pos (by have := bit_le t; omega)]
  let t := n/3
  have h := bit_le t
  have h' := bit_le (2*t+1)
  rcases (show n=3*t ∨ n=3*t+1 ∨ n=3*t+2 by dsimp [t]; omega) with h₀|h₀|h₀
  · rw [A,h₀,bit_zero,show 2*(3*t)=6*t by omega,show 4*(3*t)=6*(2*t) by omega,b0,b0]
    omega
  · rw [A,h₀,bit_one,show 2*(3*t+1)=6*t+2 by omega,show 4*(3*t+1)=6*(2*t)+4 by omega,b2,b4]
    omega
  · rw [A,h₀,bit_two,show 2*(3*t+2)=6*t+4 by omega,show 4*(3*t+2)=6*(2*t+1)+2 by omega,b4,b2]
    omega

theorem model : ConstantOffsets.Solves 1 A B := by
  refine ⟨?_, ?_, by unfold A; omega, by simp [B], ?_, ?_, equation⟩
  · intro i j h; unfold A; have := bit_le i; omega
  · intro i j h
    unfold B
    by_cases he : i/6=j/6
    · rw [he]; split <;> split <;> omega
    · split <;> split <;> omega
  · intro i j
    have := bit_le i
    unfold A B
    by_cases he : i=j/6
    · rw [he]; split <;> omega
    · split <;> omega
  · intro x hx
    let t := (x-1)/7
    let s := (x-1)%7
    have hrepr : x=7*t+s+1 := by dsimp [t,s]; omega
    have hs : s<7 := by dsimp [s]; omega
    have := bit_le t
    by_cases he : s=2+bit t
    · exact Or.inl ⟨t,by unfold A; omega⟩
    · by_cases ht : s<2+bit t
      · refine Or.inr ⟨6*t+s,?_⟩
        rw [B_at _ _ (by omega),if_neg (by omega)]
        omega
      · refine Or.inr ⟨6*t+(s-1),?_⟩
        rw [B_at _ _ (by omega),if_pos (by omega)]
        omega

theorem upper_iff {a b : ℕ → ℕ} (hs : ConstantOffsets.Solves 1 a b) (n : ℕ) :
    a n=7*n+4 ↔ bit n=1 := by
  rw [(ConstantOffsets.unique hs model).1,A]
  omega

/-- The position sequence from Conjecture 8, enumerated from index zero. -/
noncomputable def positions (a : ℕ → ℕ) := Nat.nth (fun n => a n=7*n+4)

private theorem facts {a b : ℕ → ℕ} (hs : ConstantOffsets.Solves 1 a b) :
    StrictMono (positions a) ∧ ∀ n, (∃ i, positions a i=n) ↔ bit n=1 := by
  have inf : (setOf (fun n => a n=7*n+4)).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro n
    exact ⟨9*n+1,(upper_iff hs _).mpr (Irregular.forced_one n).1,by omega⟩
  refine ⟨Nat.nth_strictMono inf,?_⟩
  intro n
  change n ∈ Set.range (Nat.nth (fun x => a x=7*x+4)) ↔ _
  rw [Nat.range_nth_of_infinite inf]
  exact upper_iff hs n

theorem eight_nonrecurrence {K : Type*} [Field K] [CharZero K] {a b : ℕ → ℕ}
    (hs : ConstantOffsets.Solves 1 a b) : ¬ EventuallyRecurrent K (positions a) :=
  enumeration_not_recurrent (facts hs).1 (facts hs).2

theorem intended_gap_values {a b : ℕ → ℕ} (hs : ConstantOffsets.Solves 1 a b) (g : ℕ) :
    (∃ i j, Irregular.Consecutive (fun n => a n=7*n+4) i j ∧ j-i=g) ↔ 1≤g ∧ g≤5 := by
  have he : (fun n => a n=7*n+4) = (fun n => Irregular.B (3*n+1)=4*n+2) := by
    funext n
    exact propext ((upper_iff hs n).trans (Irregular.lower_iff Irregular.isSolution n).symm)
  rw [he]
  exact Irregular.gap_values Irregular.isSolution g

/-- The conjectured gap set expressed directly using the authors' sequence r. -/
theorem position_gap_values {a b : ℕ → ℕ} (hs : ConstantOffsets.Solves 1 a b) (g : ℕ) :
    (∃ m, positions a (m+1)-positions a m=g) ↔ 1≤g ∧ g≤5 := by
  rw [←intended_gap_values hs g]
  obtain ⟨hm, hmem⟩ := facts hs
  have atPos (m : ℕ) : a (positions a m)=7*positions a m+4 :=
    (upper_iff hs _).mpr ((hmem _).mp ⟨m,rfl⟩)
  have inRange (n : ℕ) (hn : a n=7*n+4) := (hmem n).mpr ((upper_iff hs n).mp hn)
  constructor
  · rintro ⟨m,he⟩
    refine ⟨_,_,⟨atPos m, atPos (m+1), hm (Nat.lt_succ_self m),?_⟩,he⟩
    intro x h₁ h₂ hx
    obtain ⟨i,rfl⟩ := inRange x hx
    have := hm.lt_iff_lt.mp h₁
    have := hm.lt_iff_lt.mp h₂
    omega
  · rintro ⟨x,y,⟨hx,hy,hlt,hno⟩,he⟩
    obtain ⟨i,rfl⟩ := inRange x hx
    obtain ⟨j,rfl⟩ := inRange y hy
    have hij := hm.lt_iff_lt.mp hlt
    have hj : j=i+1 := by
      by_contra bad
      exact hno (positions a (i+1)) (hm (by omega)) (hm (by omega)) (atPos _)
    exact ⟨i,hj ▸ he⟩

theorem printed_gap_values {a b : ℕ → ℕ} (hs : ConstantOffsets.Solves 1 a b) (g : ℕ) :
    (∃ n, a (n+1)-a n=g) ↔ g=6 ∨ g=7 ∨ g=8 := by
  rw [(ConstantOffsets.unique hs model).1]
  have z : bit 0=0 := by simpa using bit_zero 0
  have o : bit 1=1 := by simpa [z] using bit_one 0
  have tw : bit 2=0 := by simpa [o] using bit_two 0
  have th : bit 3=0 := by simpa using bit_zero 1
  constructor
  · rintro ⟨n,rfl⟩
    have := bit_le n
    have := bit_le (n+1)
    unfold A
    omega
  · rintro (rfl|rfl|rfl)
    · exact ⟨1,by simp [A,o,tw]⟩
    · exact ⟨2,by simp [A,tw,th]⟩
    · exact ⟨0,by simp [A,z,o]⟩

end Complementary.C8
