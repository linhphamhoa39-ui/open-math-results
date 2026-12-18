import FibRun.Hamilton.BitRelation
import FibRun.Hamilton.Language
import FibRun.IrregularGraph
import Mathlib.Data.Nat.Bitwise

namespace FibRun.Hamilton
open RunCount IrregularDegree

private def binaryLog : ℕ → ℕ → ℕ
  | 0,_ => 0
  | fuel+1,n => if 2≤n then binaryLog fuel (n/2)+1 else 0

private theorem binaryLog_eq (fuel n : ℕ) (hn : n≤fuel) : binaryLog fuel n=n.log2 := by
  induction fuel generalizing n with
  | zero =>
    have hz : n=0 := by omega
    simp [hz,binaryLog]
  | succ fuel ih =>
    rw [binaryLog,Nat.log2]; split
    · rw [ih _ (by omega)]
    · rfl

instance (x y : ℤ) : Decidable (BitEdge x y) :=
  let z := x.toNat ^^^ y.toNat
  decidable_of_iff (z=2^(binaryLog z z)) ⟨fun h => ⟨_,h⟩,by
    rintro ⟨k,hk⟩
    change z=2^k at hk
    rw [binaryLog_eq _ _ (le_refl _),hk,Nat.log2_two_pow]⟩

private theorem xor_prefixes (d e k x y : ℕ) (hx : x<2^k) (hy : y<2^k) :
    (2^k*d+x) ^^^ (2^k*e+y) = 2^k*(d ^^^ e)+(x ^^^ y) := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hx,
    Nat.testBit_two_pow_mul_add _ hy, Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow hx hy)]
  split <;> simp [Nat.testBit_xor]

private theorem prefix_toNat (d k u : ℕ) : ((d:ℤ)*2^k+u).toNat=d*2^k+u := by
  have h : (d:ℤ)*2^k+u = (↑(d*2^k+u):ℤ) := by norm_cast
  rw [h,Int.toNat_natCast]

theorem bitEdge_prefix (d k : ℕ) {x y : ℤ} (hx : 0≤x) (hx' : x<2^k)
    (hy : 0≤y) (hy' : y<2^k) (h : BitEdge x y) :
    BitEdge ((d:ℤ)*2^k+x) ((d:ℤ)*2^k+y) := by
  lift x to ℕ using hx; lift y to ℕ using hy
  obtain ⟨b,hb⟩ := h
  refine ⟨b,?_⟩
  have p := xor_prefixes d d k x y (by exact_mod_cast hx') (by exact_mod_cast hy')
  simp only [Int.toNat_natCast] at hb
  rw [prefix_toNat,prefix_toNat]
  simpa [mul_comm] using p.trans (by simpa using hb)

theorem bitEdge_toggle (c k : ℕ) {x : ℤ} (hx : 0≤x) (hx' : x<2^k) :
    BitEdge ((c:ℤ)*2^(k+1)+x) (((c:ℤ)*2+1)*2^k+x) := by
  lift x to ℕ using hx
  refine ⟨k,?_⟩
  have hc : (c:ℤ)*2+1=(↑(c*2+1):ℤ) := by norm_cast
  rw [hc,prefix_toNat,prefix_toNat]
  have ht : (2*c) ^^^ (2*c+1) = 1 := by
    simpa [Nat.bit,two_mul] using Nat.xor_bit false c true c
  have p := xor_prefixes (2*c) (2*c+1) k x x (by exact_mod_cast hx') (by exact_mod_cast hx')
  rw [ht,Nat.xor_self,mul_one,add_zero] at p
  convert p using 2 <;> ring

private theorem little_cons (b : Bool) (x : List Bool) :
    little (b::x) = Nat.bit b (little x) := by
  cases b <;> simp [little,Nat.bit,Nat.add_comm]

private theorem little_xor {u v : List Bool} (hl : u.length=v.length) :
    (∃ k : ℕ, (little u ^^^ little v) = 2^k) ↔ AdjIn u v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil =>
      constructor
      · rintro ⟨k,h⟩; have := Nat.two_pow_pos k; simp [little] at h; omega
      · intro h; cases h
    | cons b y => simp at hl
  | cons a u ih =>
    cases v with
    | nil => simp at hl
    | cons b v =>
      have he : u.length=v.length := by simpa using hl
      rw [little_cons,little_cons,Nat.xor_bit]
      constructor
      · rintro ⟨k,h⟩
        cases k with
        | zero =>
          have hz : little u ^^^ little v = 0 := by
            simpa only [Nat.div2_bit, pow_zero] using congrArg Nat.div2 h
          have hab : b = !a := by cases a <;> cases b <;> simp_all [Nat.bit]
          have hv := little_injective he (by simpa [Nat.xor_assoc] using congrArg (· ^^^ little v) hz)
          subst v; subst b; exact .head _ _
        | succ k =>
          rw [pow_succ] at h
          have hab : a=b := by cases a <;> cases b <;> simp [Nat.bit] at h ⊢ <;> omega
          subst b
          apply AdjIn.tail; apply (ih he).mp
          exact ⟨k,by cases a <;> simp [Nat.bit] at h <;> omega⟩
      · intro adj
        cases adj with
        | head b x =>
          exact ⟨0,by cases a <;> simp [Nat.bit]⟩
        | tail b _ =>
          obtain ⟨k,h⟩ := (ih he).mpr (by assumption)
          exact ⟨k+1,by cases a <;> simp [Nat.bit,h,pow_succ] <;> omega⟩

theorem bitEdge_iff_adjIn {u v : List Bool} (hl : u.length=v.length) :
    BitEdge (little u) (little v) ↔ AdjIn u v := by
  simpa [BitEdge] using little_xor hl

/-- Appending the mandatory two zeros fixes the reading direction and preserves
the integer label. Hence no edge can be contributed by a padding coordinate. -/
@[simp] theorem little_pad (w : List Bool) : little (w++[false,false])=little w := by
  simp [little]

theorem legal_iff_host {n : ℕ} {x : ℤ} :
    Legal (n+2) x ↔ ∃ w ∈ hosts n, (little w : ℤ)=x := by
  constructor
  · rintro ⟨w,hw,hl,hx⟩
    have hp := pad_visible hw (by omega)
    refine ⟨visible w,IrregularSeries.host_iff.mpr ⟨?_,by rwa [hp]⟩,?_⟩
    · have := congrArg List.length hp; simp [hl] at this; omega
    · rw [←hp, little_pad] at hx
      simpa using hx
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨hl,hp⟩ := IrregularSeries.host_iff.mp hw
    exact ⟨_,hp,by simp [hl],by rw [little_pad]⟩

end FibRun.Hamilton
