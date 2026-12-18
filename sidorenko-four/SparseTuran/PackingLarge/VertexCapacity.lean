import SparseTuran.PackingLarge.RowLabels

namespace SparseTuran.PackingLarge

open Finset
variable {V : Type*} [DecidableEq V]

def rowUse (rows : Fin 4 → Finset V) (v : V) := (univ.filter (fun i => v ∈ rows i)).card

private def flags (a b c d : Bool) := (univ.filter (fun i : Fin 4 => ![a,b,c,d] i)).card

private theorem flags_thrice : ∀ a b c d : Bool, flags a b c d ≤ 2 →
    (((a && b) && (c || d)) || ((a || b) && (c && d))) = false := by decide

private theorem flags_twice : ∀ a b c d : Bool, flags a b c d ≤ 1 →
    (((a && b) || (c && d)) || ((a || b) && (c || d))) = false := by decide

private theorem flags_rows (rows : Fin 4 → Finset V) (v : V) :
    flags (decide (v ∈ rows 0)) (decide (v ∈ rows 1))
      (decide (v ∈ rows 2)) (decide (v ∈ rows 3)) = rowUse rows v := by
  unfold flags rowUse
  congr 1
  ext i
  fin_cases i <;> simp

theorem project_capacity (rows : Fin 4 → Finset V) (f : Fin w ↪ V) (cubic : BitVec w)
    (each : ∀ i, rowUse rows (f i) ≤ 2)
    (special : ∀ i : Fin w, cubic.getLsbD i = true → rowUse rows (f i) ≤ 1) :
    capacity (project f rows) cubic = true := by
  simp only [capacity,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro n hn
    let i : Fin w := ⟨n,hn⟩
    have h := flags_thrice _ _ _ _ ((flags_rows rows (f i)).symm ▸ each i)
    change (thrice (project f rows)).getLsbD (i : Nat) = _
    simp only [thrice,project,fromRows,BitVec.getLsbD_or,BitVec.getLsbD_and,bit_encode]
    exact h.trans (by simp)
  · apply BitVec.eq_of_getLsbD_eq
    intro n hn
    let i : Fin w := ⟨n,hn⟩
    change (twice (project f rows) &&& cubic).getLsbD (i : Nat) = _
    simp only [twice,project,fromRows,BitVec.getLsbD_or,BitVec.getLsbD_and,bit_encode]
    cases hc : cubic.getLsbD i with
    | false => simp
    | true =>
      have h := flags_twice _ _ _ _ ((flags_rows rows (f i)).symm ▸ special i hc)
      simp [h]

theorem rowUse_label {F : Family V} {rows : Fin 4 ↪ Finset V} (hr : univ.map rows = F) (v : V) :
    rowUse rows v = (F.filter (v ∈ ·)).card := by
  rw [← hr,Finset.filter_map,Finset.card_map]
  rfl

end SparseTuran.PackingLarge
