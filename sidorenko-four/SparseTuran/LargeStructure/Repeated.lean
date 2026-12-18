import SparseTuran.LargeStructure.Restored

namespace SparseTuran.LargeStructure

open Finset

variable {V : Type*} [DecidableEq V]

/-- The labels of the two isolated edges and the three rows through the
restored cubic point, still on the original vertex type. -/
structure CoreShape (X Y : Finset V) (F : Family V) where
  w : V
  tail : Finset V
  armA : Finset V
  armB : Finset V
  tailSize : tail.card = 3
  sizeA : armA.card = 2
  sizeB : armB.card = 2
  notTail : w ∉ tail
  armDisjoint : Disjoint armA armB
  first : X = insert w tail
  second : Y = armA ∪ armB
  rowFamily : F = {insert w armA,insert w armB,tail}

private theorem repeated_on_first {X Y A B C : Finset V} {w : V}
    (wx : w ∈ X) (wa : w ∈ A) (wb : w ∈ B)
    (cx : X.card = 4) (cy : Y.card = 4) (xy : Disjoint X Y)
    (sa : A.card = 3) (sb : B.card = 3) (sc : C.card = 3)
    (full : A ∪ B ∪ C = X ∪ Y) (wc : w ∉ C) (inter : A ∩ B = {w})
    (block : ∀ x ∈ X, ∀ y ∈ Y, ¬ (∀ e ∈ ({A,B,C} : Family V), x ∈ e ∨ y ∈ e)) :
    Nonempty (CoreShape X Y {A,B,C}) := by
  have cX : C ⊆ X := by
    intro v hv
    have vu : v ∈ X ∪ Y := full ▸ mem_union_right _ hv
    rcases mem_union.mp vu with vx|vy
    · exact vx
    · apply False.elim
      apply block w wx v vy
      intro e he
      simp only [mem_insert,mem_singleton] at he
      rcases he with rfl|rfl|rfl
      · exact Or.inl wa
      · exact Or.inl wb
      · exact Or.inr hv
  have xeq : X = insert w C := by
    apply (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨wx,cX⟩) _).symm
    rw [card_insert_of_not_mem wc,sc,cx]
  have ac : (A.erase w).card = 2 := by rw [card_erase_of_mem wa,sa]
  have bc : (B.erase w).card = 2 := by rw [card_erase_of_mem wb,sb]
  have yeq : Y = A.erase w ∪ B.erase w := by
    apply eq_of_subset_of_card_le _ ((card_union_le _ _).trans (by rw [ac,bc,cy]))
    intro v hv
    have vw : v ≠ w := fun eq => disjoint_left.mp xy wx (eq ▸ hv)
    have vu : v ∈ A ∪ B ∪ C := full.symm ▸ mem_union_right _ hv
    rcases mem_union.mp vu with vu|vc
    · rcases mem_union.mp vu with va|vb
      · exact mem_union_left _ (mem_erase.mpr ⟨vw,va⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨vw,vb⟩)
    · exact (disjoint_left.mp xy (cX vc) hv).elim
  refine ⟨⟨w,C,A.erase w,B.erase w,sc,ac,bc,wc,?_,xeq,yeq,?_⟩⟩
  · rw [disjoint_left]
    intro v va vb
    have h : v ∈ A ∩ B := mem_inter.mpr ⟨(mem_erase.mp va).2,(mem_erase.mp vb).2⟩
    rw [inter,mem_singleton] at h
    exact (mem_erase.mp va).1 h
  · rw [insert_erase wa,insert_erase wb]

theorem repeated_rows {X Y A B C : Finset V} (cx : X.card = 4) (cy : Y.card = 4)
    (xy : Disjoint X Y) (sa : A.card = 3) (sb : B.card = 3) (sc : C.card = 3)
    (cover : X ∪ Y ⊆ A ∪ B ∪ C) (overlap : ¬ Disjoint A B)
    (block : ∀ x ∈ X, ∀ y ∈ Y, ¬ (∀ e ∈ ({A,B,C} : Family V), x ∈ e ∨ y ∈ e)) :
    Nonempty (CoreShape X Y {A,B,C}) ∨ Nonempty (CoreShape Y X {A,B,C}) := by
  obtain ⟨w,wa,wb⟩ := not_disjoint_iff.mp overlap
  have sxy : (X∪Y).card = 8 := by rw [card_union_of_disjoint xy,cx,cy]
  have lap := card_union_add_card_inter A B
  have join := card_union_add_card_inter (A∪B) C
  have hi := card_pos.mpr (show (A∩B).Nonempty from ⟨w,mem_inter.mpr ⟨wa,wb⟩⟩)
  have low := card_le_card cover
  have full := (eq_of_subset_of_card_le cover (by omega)).symm
  have inter : A ∩ B = {w} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr
    (mem_inter.mpr ⟨wa,wb⟩)) (by rw [card_singleton]; omega)).symm
  have empty : (A∪B) ∩ C = ∅ := card_eq_zero.mp (by omega)
  have wc : w ∉ C := fun h => disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr empty)
    (mem_union_left _ wa) h
  have wxy : w ∈ X∪Y := full ▸ mem_union_left _ (mem_union_left _ wa)
  rcases mem_union.mp wxy with wx|wy
  · exact Or.inl (repeated_on_first wx wa wb cx cy xy sa sb sc full wc inter block)
  · apply Or.inr
    apply repeated_on_first wy wa wb cy cx xy.symm sa sb sc (full.trans (union_comm X Y)) wc inter
    intro y hy x hx bad
    exact block x hx y hy (fun e he => (bad e he).symm)

end SparseTuran.LargeStructure
