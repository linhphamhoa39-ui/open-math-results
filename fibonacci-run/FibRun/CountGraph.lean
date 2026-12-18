import FibRun.CountLanguage
import FibRun.CountReflection
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace FibRun.RunCount

def decode : ℕ → ℕ → List Bool
  | 0, _ => []
  | n+1, i => if i < 2^n then false :: decode n i else true :: decode n (i-2^n)

@[simp] theorem decode_length (n i : ℕ) : (decode n i).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [decode]; split <;> simp [ih]

theorem decode_index (w : List Bool) : decode w.length (index w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [decode,index,index_lt,ih]

theorem index_decode (n i : ℕ) (h : i < 2^n) : index (decode n i) = i := by
  induction n generalizing i with
  | zero => simp at h; subst i; rfl
  | succ n ih =>
    rw [Nat.pow_succ] at h
    by_cases hi : i < 2^n
    · simp [decode,hi,index,ih i hi]
    · simp [decode,hi,index,ih (i-2^n) (by omega)]; omega

/-- Literal finite set of neighbors: one changed bit and a run-constrained padded label. -/
def neighbors (w : List Bool) : Finset (List Bool) := ((flips w).filter valid).toFinset

theorem mem_neighbors {w v : List Bool} : v ∈ neighbors w ↔
    AdjIn w v ∧ Padded (v++[false,false]) := by
  simp [neighbors,flips_spec,valid,accepts_iff_padded]

theorem card_neighbors (w : List Bool) : (neighbors w).card = degree w := by
  unfold neighbors degree
  rw [List.toFinset_card_of_nodup ((flips_nodup w).filter _),List.countP_eq_length_filter]

/-- All length-m words, independent of validity. -/
def allWords (m : ℕ) := (Finset.range (2^m)).image (decode m)

theorem mem_allWords {w : List Bool} {m : ℕ} : w ∈ allWords m ↔ w.length = m := by
  simp only [allWords,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨i,_,rfl⟩; exact decode_length _ _
  · rintro rfl; exact ⟨_,index_lt w,decode_index w⟩

/-- The host vertex set is the finite collection of words whose two-zero padding is in the published language. -/
noncomputable def hosts (m : ℕ) : Finset (List Bool) := by
  classical
  exact (allWords m).filter (fun w => Padded (w++[false,false]))

/-- The original graph joins two valid labels when their Hamming distance is one. -/
noncomputable def literalNeighbors (m : ℕ) (w : List Bool) : Finset (List Bool) :=
  (hosts m).filter (fun v => mismatches w v = 1)

private theorem adj_length {w v : List Bool} (h : AdjIn w v) : w.length = v.length := by
  induction h with
  | head => rfl
  | tail _ _ ih => simpa using ih

theorem literalNeighbors_eq {m : ℕ} (w : List Bool) (hl : w.length = m) : literalNeighbors m w = neighbors w := by
  classical
  ext v
  simp only [literalNeighbors,hosts,Finset.mem_filter,mem_allWords,mem_neighbors]
  constructor
  · rintro ⟨⟨hv,hp⟩,hm⟩; exact ⟨(adjIn_iff_one (hl.trans hv.symm)).mpr hm,hp⟩
  · rintro ⟨ha,hp⟩
    have hv := adj_length ha
    exact ⟨⟨hv.symm.trans hl,hp⟩,(adjIn_iff_one hv).mp ha⟩

/-- Degree-two vertices computed by filtering the literal host using its Hamming-distance-one edges. -/
noncomputable def degreeTwoVertices (m : ℕ) : Finset (List Bool) :=
  (hosts m).filter (fun w => (literalNeighbors m w).card=2)

theorem membership {m : ℕ} {w : List Bool} : w ∈ degreeTwoVertices m ↔
    w.length = m ∧ valid w = true ∧ degree w = 2 := by
  classical
  simp only [degreeTwoVertices,hosts,Finset.mem_filter,mem_allWords]
  constructor
  · rintro ⟨⟨hl,hp⟩,hd⟩
    rw [literalNeighbors_eq w hl,card_neighbors] at hd
    exact ⟨hl,(accepts_iff_padded _).mpr hp,hd⟩
  · rintro ⟨hl,hp,hd⟩
    exact ⟨⟨hl,(accepts_iff_padded _).mp hp⟩,by rwa [literalNeighbors_eq w hl,card_neighbors]⟩

private theorem classified {m a b : ℕ} (ha : a<2^m) (hb : b<2^m)
    (hm : degreeTwoMask m = (1 <<< a) ||| (1 <<< b)) :
    degreeTwoVertices m = {decode m a,decode m b} := by
  classical
  ext w
  rw [membership]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  have spec (u : List Bool) (hu : u.length=m) :
      valid u = true ∧ degree u = 2 ↔ a=index u ∨ b=index u := by
    rw [← mask_spec, hu, hm]
    simp [Nat.shiftLeft_eq,Nat.testBit_two_pow]
  constructor
  · rintro ⟨hl,hd⟩
    rcases (spec w hl).mp hd with ha'|hb'
    · left; rw [ha',← hl,decode_index]
    · right; rw [hb',← hl,decode_index]
  · rintro (rfl|rfl)
    · exact ⟨decode_length _ _,(spec _ (decode_length _ _)).mpr (Or.inl (index_decode _ _ ha).symm)⟩
    · exact ⟨decode_length _ _,(spec _ (decode_length _ _)).mpr (Or.inr (index_decode _ _ hb).symm)⟩

private theorem counted {m a b : ℕ} (ha : a<2^m) (hb : b<2^m) (hab : a≠b)
    (hm : degreeTwoMask m = (1 <<< a) ||| (1 <<< b)) : (degreeTwoVertices m).card = 2 := by
  rw [classified ha hb hm, Finset.card_pair]
  intro h
  exact hab (by simpa [index_decode _ _ ha,index_decode _ _ hb] using congrArg index h)

theorem graphCounts : (degreeTwoVertices 13).card = 2 ∧ (degreeTwoVertices 15).card = 2 ∧
    (degreeTwoVertices 17).card = 2 ∧ (degreeTwoVertices 19).card = 2 :=
  ⟨counted (by decide) (by decide) (by decide) masks.1,
   counted (by decide) (by decide) (by decide) masks.2.1,
   counted (by decide) (by decide) (by decide) masks.2.2.1,
   counted (by decide) (by decide) (by decide) masks.2.2.2⟩

open Polynomial

/-- The published generating function, counted directly by its graph-theoretic definition. -/
noncomputable def graphSeries : PowerSeries ℚ :=
  PowerSeries.mk (fun m => if m=0 then 0 else ((degreeTwoVertices m).card : ℚ))

/-- The t^19 coefficient of the numerator forced by Conjecture 6.7 is zero. -/
theorem graphCoefficient : PowerSeries.coeff ℚ 19 ((1-PowerSeries.X^2)^3 * graphSeries) = 0 := by
  let t : PowerSeries ℚ := PowerSeries.X
  have expansion : (1-t^2)^3 * graphSeries = graphSeries -
      PowerSeries.C ℚ 3*(t^2*graphSeries) + PowerSeries.C ℚ 3*(t^4*graphSeries) - t^6*graphSeries := by
    have h : PowerSeries.C ℚ 3 = 3 := map_ofNat _ _
    rw [h]; ring
  change PowerSeries.coeff ℚ 19 ((1-t^2)^3 * graphSeries) = 0
  rw [expansion]
  obtain ⟨c13,c15,c17,c19⟩ := graphCounts
  simp [t, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',graphSeries,c13,c15,c17,c19]

/-- Direct graph-theoretic counterexample, with no use of the published enumerator or its examples. -/
theorem conjecture67_false_from_graph : ¬ ∃ p : ℚ[X], p.natDegree = 19 ∧
    (p : PowerSeries ℚ) = (1-PowerSeries.X^2)^3 * graphSeries := by
  rintro ⟨p,hd,h⟩
  have hp : p ≠ 0 := by intro hz; simp [hz] at hd
  have hc := congrArg (PowerSeries.coeff ℚ 19) h
  rw [Polynomial.coeff_coe,graphCoefficient,← hd,Polynomial.coeff_natDegree] at hc
  exact (Polynomial.leadingCoeff_ne_zero.mpr hp) hc

end FibRun.RunCount
