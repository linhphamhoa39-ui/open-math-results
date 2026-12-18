import Mathlib.Tactic

namespace SparseTuran.PackingSmall

open Finset

/-- For each center triple, record the number of its three points in the cubic part. -/
abbrev CoreCounts := Fin 4 → Fin 4

def total (f : CoreCounts) : ℕ :=
  (f 0).val + (f 1).val + (f 2).val + (f 3).val

/-- Exchanging at a cubic point leaves either three or nine cubic slots on the
other three rows, because each restored doubled triangle accounts for six slots. -/
def SwapCounts (f : CoreCounts) : Prop :=
  ∀ i, (f i).val > 0 →
    total f = (f i).val + 3 ∨ total f = (f i).val + 9

/-- The two possible mixed row shapes, with the positions of the pure rows left free. -/
theorem classify (f : CoreCounts) (h : SwapCounts f) :
    (∀ i, f i = 0) ∨ (∀ i, f i = 3) ∨ (∀ i, f i = 1) ∨
      ((∀ i, f i = 0 ∨ f i = 3) ∧ total f = 6) := by
  have table : ∀ a b c d : Fin 4, let g : CoreCounts := ![a,b,c,d]
      SwapCounts g →
      (∀ i, g i = 0) ∨ (∀ i, g i = 3) ∨ (∀ i, g i = 1) ∨
        ((∀ i, g i = 0 ∨ g i = 3) ∧ total g = 6) := by
    unfold SwapCounts total
    decide
  have same : f = ![f 0, f 1, f 2, f 3] := by
    funext i
    fin_cases i <;> rfl
  exact same ▸ (table (f 0) (f 1) (f 2) (f 3) (same ▸ h))

private theorem other_row (a b : Fin 4) : ∃ i : Fin 4, a ≠ i ∧ b ≠ i := by
  revert a b
  decide

/-- Four rows of two triangle points cannot have the property that, after
deleting any row, all remaining six are distinct members of one six-point block. -/
theorem four_mixed_impossible {V B : Type*} [DecidableEq V] [Fintype V]
    [DecidableEq B] (label : Fin 4 × Fin 2 → V) (block : V → B)
    (capacity : ∀ b, (univ.filter (fun v => block v = b)).card ≤ 6)
    (slices : ∀ (i : Fin 4) (u v : Fin 4 × Fin 2), u.1 ≠ i → v.1 ≠ i →
      block (label u) = block (label v) ∧ (label u = label v → u = v)) : False := by
  have coexist (u v : Fin 4 × Fin 2) :
      block (label u) = block (label v) ∧ (label u = label v → u = v) := by
    obtain ⟨i, hu, hv⟩ := other_row u.1 v.1
    exact slices i u v hu hv
  let b := block (label (0, 0))
  have sub : univ.image label ⊆ univ.filter (fun v => block v = b) := by
    intro v hv
    obtain ⟨u, _, rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨mem_univ _, (coexist u (0,0)).1⟩
  have h := (card_le_card sub).trans (capacity b)
  have inj : Function.Injective label := fun u v => (coexist u v).2
  rw [card_image_of_injective _ inj] at h
  simp at h

/-- The HY inequality after removing two cubic points with exactly one common edge
forces a drop of at least two in the integer transversal number. -/
theorem pair_drop {n e t n' e' t' : ℕ} (tight : 12*t = 3*n + 2*e)
    (vertices : n = n' + 2) (edges : e = e' + 5)
    (hy : 12*t' ≤ 3*n' + 2*e') : t' + 2 ≤ t := by omega

end SparseTuran.PackingSmall
