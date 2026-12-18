import SparseTuran.PackingLarge.RowLabels

namespace SparseTuran.PackingLarge

open Finset
variable {V : Type*} [DecidableEq V]

def rowCounts (rows : Fin 4 → Finset V) (S : Finset V) : Counts :=
  fromRows (fun i => BitVec.ofNat 4 (rows i ∩ S).card)

theorem counts_project (hw : w = 6 ∨ w = 9) (f : Fin w ↪ V) (rows : Fin 4 → Finset V) :
    counts (project f rows) = rowCounts rows (ambient f) := by
  apply Four.ext_entry
  intro i
  simp only [counts,entry_map,project,entry_fromRows,rowCounts]
  have h := card_verts hw f (encode f (rows i))
  rw [verts_encode] at h
  rw [h,BitVec.ofNat_toNat]
  rfl

theorem atMostThree_of_bounds (n : Counts) (h : ∀ i, (n.entry i).toNat ≤ 3) :
    atMostThree n = true := by
  have ha := h 0
  have hb := h 1
  have hc := h 2
  have hd := h 3
  change n.a.toNat ≤ 3 at ha
  change n.b.toNat ≤ 3 at hb
  change n.c.toNat ≤ 3 at hc
  change n.d.toNat ≤ 3 at hd
  simp only [atMostThree,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩

theorem bounded_rowCounts (rows : Fin 4 → Finset V) (h : ∀ i, (rows i).card ≤ 3) (S : Finset V) :
    atMostThree (rowCounts rows S) = true := by
  apply atMostThree_of_bounds
  intro i
  have le := (card_le_card ((inter_subset_left : rows i ∩ S ⊆ rows i))).trans (h i)
  have small : (rows i ∩ S).card < 2^4 := by omega
  simp only [rowCounts,entry_fromRows,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  exact le

theorem rowCounts_union (rows : Fin 4 → Finset V) (A B : Finset V) (dis : Disjoint A B) :
    rowCounts rows (A ∪ B) = (rowCounts rows A).zip (·+·) (rowCounts rows B) := by
  apply Four.ext_entry
  intro i
  have h : Disjoint (rows i ∩ A) (rows i ∩ B) :=
    dis.mono (inter_subset_right ..) (inter_subset_right ..)
  simp only [rowCounts,entry_fromRows,entry_zip,inter_union_distrib_left,card_union_of_disjoint h]
  exact BitVec.ofNat_add _ _

theorem row_subset_of_full (rows : Fin 4 → Finset V) (sz : ∀ i, (rows i).card = 3)
    (S : Finset V) (h : rowCounts rows S = ⟨3,3,3,3⟩) : ∀ i, rows i ⊆ S := by
  intro i
  have le := card_le_card ((inter_subset_left : rows i ∩ S ⊆ rows i))
  have small : (rows i ∩ S).card < 2^4 := by have := sz i; omega
  have he := congrArg (fun n : Counts => (n.entry i).toNat) h
  have three : ((⟨3,3,3,3⟩ : Counts).entry i).toNat = 3 := by fin_cases i <;> rfl
  simp only [rowCounts,entry_fromRows,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,three] at he
  have size := sz i
  have eq := Finset.eq_of_subset_of_card_le ((inter_subset_left : rows i ∩ S ⊆ rows i)) (by omega : (rows i).card ≤ (rows i ∩ S).card)
  exact eq ▸ (inter_subset_right : rows i ∩ S ⊆ S)

end SparseTuran.PackingLarge
