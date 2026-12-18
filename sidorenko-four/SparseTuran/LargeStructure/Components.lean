import SparseTuran.Matching.Partition

namespace SparseTuran.LargeStructure

open Finset Matching

variable {V : Type*} [DecidableEq V]

theorem triangle_ground (A B C : Finset V) :
    ground ({A∪B,A∪C,B∪C} : Family V) = A∪B∪C := by
  ext v
  simp [ground]
  tauto

theorem model_sizes {D : Family V} (m : CMModel D) :
    (D.card = 1 ∧ (ground D).card = 4) ∨ (D.card = 3 ∧ (ground D).card = 6) := by
  cases m with
  | singleton e he => exact Or.inl (by simp [ground,he])
  | triangle A B C a b c ab ac bc =>
    right
    have diff (U Z S : Finset V) (d : Disjoint U Z) (d' : Disjoint U S)
        (pos : U.Nonempty) : U ∪ Z ≠ Z ∪ S := by
      intro eq
      obtain ⟨u,hu⟩ := pos
      have h : u ∈ Z ∪ S := eq ▸ mem_union_left _ hu
      rcases mem_union.mp h with h|h
      · exact disjoint_left.mp d hu h
      · exact disjoint_left.mp d' hu h
    have A0 := card_pos.mp (show 0 < A.card by omega)
    have B0 := card_pos.mp (show 0 < B.card by omega)
    have h1 : A∪B ≠ A∪C := by rw [union_comm A B]; exact diff B A C ab.symm bc B0
    have h2 := diff A B C ab ac A0
    have h3 : A∪C ≠ B∪C := by rw [union_comm B C]; exact diff A C B ac ab A0
    refine ⟨by simp [h1,h2,h3],?_⟩
    rw [triangle_ground,card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨ac,bc⟩),
      card_union_of_disjoint ab,a,b,c]

theorem single_model {D : Family V} (m : CMModel D) (size : D.card = 1) :
    ∃ e, D = {e} ∧ e.card = 4 := by
  obtain ⟨e,he⟩ := card_eq_one.mp size
  obtain ⟨_,nodes⟩ := (model_sizes m).resolve_right (by omega)
  exact ⟨e,he,by simpa [he,ground] using nodes⟩

private theorem good_triangle_pair {A B C : Finset V} {x : V}
    (ca : A.card = 2) (cb : B.card = 2) :
    ∃ T : Finset V, Hits {A∪B,A∪C,B∪C} T ∧ T.card ≤ 2 ∧ (x ∈ A∪B∪C → x ∈ T) := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
  have pickAB (u : V) (hu : u ∈ A) (v : V) (hv : v ∈ B) :
      Hits {A∪B,A∪C,B∪C} {u,v} := by
    intro e he
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact ⟨u,mem_union_left _ hu,by simp⟩
    · exact ⟨u,mem_union_left _ hu,by simp⟩
    · exact ⟨v,mem_union_left _ hv,by simp⟩
  have card2 (u v : V) : ({u,v} : Finset V).card ≤ 2 := by
    simpa using card_insert_le u ({v} : Finset V)
  by_cases hxA : x ∈ A
  · exact ⟨{x,b},pickAB x hxA b hb,card2 ..,by simp⟩
  by_cases hxB : x ∈ B
  · exact ⟨{a,x},pickAB a ha x hxB,card2 ..,by simp⟩
  by_cases hxC : x ∈ C
  · refine ⟨{a,x},?_,card2 ..,by simp⟩
    intro e he
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact ⟨a,mem_union_left _ ha,by simp⟩
    · exact ⟨a,mem_union_left _ ha,by simp⟩
    · exact ⟨x,mem_union_right _ hxC,by simp⟩
  exact ⟨{a,b},pickAB a ha b hb,card2 ..,by simp [hxA,hxB,hxC]⟩

/-- An optional vertex can be included in a two-point transversal of its
doubled triangle. -/
theorem triangle_choice (x : V) {D : Family V} (h : CMModel D) (size : D.card = 3) :
    ∃ T : Finset V, Hits D T ∧ T.card ≤ 2 ∧ (x ∈ ground D → x ∈ T) := by
  cases h with
  | singleton e he => simp at size
  | triangle A B C ca cb cc _ _ _ =>
    rw [triangle_ground]
    exact good_triangle_pair ca cb

theorem choices (x : V) (B : Finset (Family V)) (models : ∀ D ∈ B, CMModel D ∧ D.card = 3) :
    ∃ T : Finset V, Hits (B.biUnion id) T ∧ T.card ≤ 2*B.card ∧
      (x ∈ B.biUnion ground → x ∈ T) := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨∅,by simp [Hits],by simp,by simp⟩
  | @insert D B fresh ih =>
    obtain ⟨md,sd⟩ := models D (mem_insert_self ..)
    obtain ⟨U,hu,cu,xu⟩ := triangle_choice x md sd
    obtain ⟨T,ht,ct,xt⟩ := ih (fun d hd => models d (mem_insert_of_mem hd))
    refine ⟨U∪T,?_,?_,?_⟩
    · intro e he
      rw [biUnion_insert] at he
      rcases mem_union.mp he with h|h
      · obtain ⟨v,hv,ht⟩ := hu e h
        exact ⟨v,hv,mem_union_left _ ht⟩
      · obtain ⟨v,hv,ht⟩ := ht e h
        exact ⟨v,hv,mem_union_right _ ht⟩
    · have h := card_union_le U T
      rw [card_insert_of_not_mem fresh]
      omega
    · rw [biUnion_insert]
      intro hx
      rcases mem_union.mp hx with h|h
      · exact mem_union_left _ (xu h)
      · exact mem_union_right _ (xt h)

end SparseTuran.LargeStructure
