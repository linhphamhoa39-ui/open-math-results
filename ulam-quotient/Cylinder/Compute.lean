import Std

namespace Cylinder

abbrev Point := Nat × Nat

/-- Order the two summands so that an unordered decomposition has one representative. -/
def Before (p q : Point) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

instance (p q : Point) : Decidable (Before p q) :=
  inferInstanceAs (Decidable (_ ∨ _))

def readRow (rows : List (List Nat)) (d : Nat) : List Nat :=
  rows[d]?.getD []

/-- Pair rows of degrees a and d-a once, for 1 ≤ a ≤ d/2. -/
private def complementaryRows (rows : List (List Nat)) (d : Nat) :=
  let lower := rows.drop 1
  ((lower.zip lower.reverse).take (d / 2)).zipIdx 1

private theorem complementaryRows_eq {rows : List (List Nat)} {d : Nat} (hr : rows.length = d) :
    complementaryRows rows d = (List.range' 1 (d / 2)).map fun a =>
      ((readRow rows a, readRow rows (d - a)), a) := by
  apply List.ext_getElem
  · simp [complementaryRows, hr]
    omega
  · intro i hl hr'
    simp [complementaryRows, hr] at hl hr'
    simp [complementaryRows, List.getElem_zip, List.getElem_reverse, readRow, hr]
    rw [List.getElem?_eq_getElem (by omega : 1 + i < rows.length),
      List.getElem?_eq_getElem (by omega : d - (1 + i) < rows.length)]
    simp only [Option.getD_some]
    constructor <;> congr 1 <;> omega

private def pairs (rows : List (List Nat)) (d : Nat) : List (Point × Point) :=
  (complementaryRows rows d).flatMap fun ((first, second), a) =>
    first.flatMap fun i => second.map fun j => ((a, i), (d - a, j))

private def onlyOne {α : Type} [BEq α] : List α → Bool
  | [] => false
  | x :: xs => xs.all (· == x)

private theorem onlyOne_iff {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    onlyOne l = true ↔ ∃ x, x ∈ l ∧ ∀ y ∈ l, y = x := by
  cases l with
  | nil => simp [onlyOne]
  | cons x xs =>
    simp only [onlyOne, List.all_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · intro h
      exact ⟨x, Or.inl rfl, fun y hy => hy.elim id (h y)⟩
    · rintro ⟨z, _, h⟩ y hy
      exact (h y (Or.inr hy)).trans (h x (Or.inl rfl)).symm

private def eligible (n d r : Nat) (p : Point × Point) : Prop :=
  p.2.1 < d ∧ Before p.1 p.2 ∧ (p.1.2 + p.2.2) % n = r

private instance (n d r : Nat) (p : Point × Point) : Decidable (eligible n d r p) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def nextRow (n d : Nat) (rows : List (List Nat)) : List Nat :=
  (List.range n).filter fun r =>
    decide (d = 1 ∧ (r = 0 ∨ r = 1 % n)) ||
      onlyOne ((pairs rows d).filter fun p => decide (eligible n d r p))

private def layers (n : Nat) : Nat → List (List Nat)
  | 0 => []
  | d + 1 =>
    let rows := layers n d
    rows ++ [nextRow n d rows]

/-- Membership is defined at every degree, using all earlier rows. -/
def IsUlam (n d r : Nat) : Prop := r ∈ nextRow n d (layers n d)

private theorem layers_length (n d : Nat) : (layers n d).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [layers, ih]

private theorem read_earlier {n d k : Nat} (hk : k < d) :
    readRow (layers n d) k = nextRow n k (layers n k) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : k < d
    · simpa only [layers, readRow, List.getElem?_append_left (layers_length n d ▸ h)]
        using ih h
    · have e : k = d := by omega
      subst k
      simp [layers, readRow, List.getElem?_append_right (Nat.le_refl _), layers_length]

/-- A representation by two distinct earlier members, written in strict order. -/
def Rep (n d r : Nat) (p : Point × Point) : Prop :=
  p.1.1 < d ∧ p.2.1 < d ∧ p.1.1 + p.2.1 = d ∧ Before p.1 p.2 ∧
  (p.1.2 + p.2.2) % n = r ∧ IsUlam n p.1.1 p.1.2 ∧ IsUlam n p.2.1 p.2.2

private theorem mem_candidates (n d r : Nat) (p : Point × Point) :
    p ∈ (pairs (layers n d) d).filter (fun q => decide (eligible n d r q)) ↔
      Rep n d r p := by
  obtain ⟨⟨a,i⟩,b,j⟩ := p
  simp only [List.mem_filter, pairs, complementaryRows_eq (layers_length n d), List.flatMap_map,
    Function.comp_apply, List.mem_flatMap, List.mem_range'_1, List.mem_map,
    Prod.mk.injEq, decide_eq_true_eq, eligible, Rep]
  constructor
  · rintro ⟨⟨x, ⟨hx0, hx2⟩, y, hy, z, hz, ⟨rfl, rfl⟩, rfl, rfl⟩, hb, hlt, hmod⟩
    have hx : x < d := by omega
    rw [read_earlier hx] at hy
    rw [read_earlier hb] at hz
    exact ⟨hx, hb, by omega, hlt, hmod, hy, hz⟩
  · rintro ⟨ha, hb, hab, hlt, hmod, hi, hj⟩
    have e : d - a = b := by omega
    have hal : 1 ≤ a ∧ a < 1 + d / 2 := by
      unfold Before at hlt
      simp at hlt
      omega
    refine ⟨⟨a, hal, i, ?_, j, ?_, ⟨rfl, rfl⟩, e, rfl⟩, hb, hlt, hmod⟩
    · exact (read_earlier ha).symm ▸ hi
    · rw [e, read_earlier hb]
      exact hj

/-- The unbounded row definition satisfies the distinct-summand Ulam recurrence. -/
theorem isUlam_iff (n d r : Nat) :
    IsUlam n d r ↔ r < n ∧ ((d = 1 ∧ (r = 0 ∨ r = 1 % n)) ∨
      ∃ p, Rep n d r p ∧ ∀ q, Rep n d r q → q = p) := by
  rw [IsUlam, nextRow, List.mem_filter]
  simp only [List.mem_range, Bool.or_eq_true, decide_eq_true_eq, onlyOne_iff, mem_candidates]



/-- Check one certificate row against its entire prefix by the defining recurrence. -/
def checkRow (n : Nat) (rows : List (List Nat)) (d : Nat) : Bool :=
  nextRow n d (rows.take d) == readRow rows d

private theorem layers_certificate {n d : Nat} {rows : List (List Nat)}
    (valid : ∀ k < rows.length, checkRow n rows k = true) (hd : d ≤ rows.length) :
    layers n d = rows.take d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h : d < rows.length := by omega
    rw [layers, ih (by omega), List.take_succ_eq_append_getElem h,
      beq_iff_eq.mp (valid d h)]
    simp [readRow, List.getElem?_eq_getElem h]

/-- A row certificate proves membership in the unbounded Ulam set at every covered degree. -/
theorem mem_checkedRow {n d r : Nat} {rows : List (List Nat)}
    (valid : ∀ k < rows.length, checkRow n rows k = true) (hd : d < rows.length) :
    IsUlam n d r ↔ r ∈ readRow rows d := by
  rw [IsUlam, layers_certificate valid (by omega), beq_iff_eq.mp (valid d hd)]

end Cylinder
