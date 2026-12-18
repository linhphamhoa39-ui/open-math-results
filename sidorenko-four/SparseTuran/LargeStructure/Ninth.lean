import SparseTuran.LargeStructure.Repeated

namespace SparseTuran.LargeStructure

open Finset

variable {V : Type*} [DecidableEq V]

private theorem two_representatives {X Y A B : Finset V} (cx : X.card = 4) (cy : Y.card = 4)
    (sa : A.card = 3) (sb : B.card = 3) (ab : Disjoint A B)
    (sup : A ∪ B ⊆ X ∪ Y) :
    ∃ x ∈ X, ∃ y ∈ Y, (x ∈ A ∨ y ∈ A) ∧ (x ∈ B ∨ y ∈ B) := by
  classical
  have six : (A ∪ B).card = 6 := by rw [card_union_of_disjoint ab,sa,sb]
  have out (T : Finset V) (four : T.card = 4) : ∃ v ∈ A∪B, v ∉ T := by
    by_contra! h
    have h' := card_le_card (show A∪B ⊆ T from fun v hv => h v hv)
    omega
  by_cases ax : (A ∩ X).Nonempty
  · by_cases by' : (B ∩ Y).Nonempty
    · obtain ⟨x,hx⟩ := ax
      obtain ⟨y,hy⟩ := by'
      exact ⟨x,(mem_inter.mp hx).2,y,(mem_inter.mp hy).2,
        Or.inl (mem_inter.mp hx).1,Or.inr (mem_inter.mp hy).1⟩
    obtain ⟨y,hy,nx⟩ := out X cx
    have yY := (mem_union.mp (sup hy)).resolve_left nx
    have yA := (mem_union.mp hy).resolve_right (fun hx => by' ⟨y,mem_inter.mpr ⟨hx,yY⟩⟩)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
    have xX := (mem_union.mp (sup (mem_union_right _ hx))).resolve_right
      (fun hy => by' ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩)
    exact ⟨x,xX,y,yY,Or.inr yA,Or.inl hx⟩
  · obtain ⟨x,hx,ny⟩ := out Y cy
    have xX := (mem_union.mp (sup hx)).resolve_right ny
    have xB := (mem_union.mp hx).resolve_left (fun h => ax ⟨x,mem_inter.mpr ⟨h,xX⟩⟩)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < A.card by omega)
    have yY := (mem_union.mp (sup (mem_union_left _ hy))).resolve_left
      (fun h => ax ⟨y,mem_inter.mpr ⟨hy,h⟩⟩)
    exact ⟨x,xX,y,yY,Or.inr hy,Or.inl xB⟩

/-- When the ninth point lies outside the two four-edges, whichever row
contains it may be hit in its own triangle. -/
private theorem ninth_outside {X Y A B C : Finset V} {z : V}
    (cx : X.card = 4) (cy : Y.card = 4) (sa : A.card = 3) (sb : B.card = 3)
    (ab : Disjoint A B) (za : z ∉ A) (zb : z ∉ B) (zc : z ∈ C)
    (all : A∪B∪C = insert z (X∪Y)) :
    ∃ x ∈ X, ∃ y ∈ Y, ∀ e ∈ ({A,B,C} : Family V), x ∈ e ∨ y ∈ e ∨ z ∈ e := by
  have sup : A ∪ B ⊆ X ∪ Y := by
    intro v hv
    have vn : v ≠ z := by rintro rfl; exact (mem_union.mp hv).elim za zb
    have mem : v ∈ insert z (X∪Y) := all ▸ mem_union_left _ hv
    exact (mem_insert.mp mem).resolve_left vn
  obtain ⟨x,hx,y,hy,ha,hb⟩ := two_representatives cx cy sa sb ab sup
  refine ⟨x,hx,y,hy,?_⟩
  intro e he
  simp only [mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · tauto
  · tauto
  · tauto

set_option maxHeartbeats 1000000 in
/-- Complete local nine-slot classification on an arbitrary vertex type. -/
theorem classify_ninth {X Y : Finset V} {F : Family V} (cx : X.card = 4) (cy : Y.card = 4)
    (xy : Disjoint X Y) (three : F.card = 3) (size : Uniform F 3)
    (cover : X ∪ Y ⊆ F.biUnion id)
    (badPair : ∀ x ∈ X, ∀ y ∈ Y, ¬ (∀ e ∈ F, x ∈ e ∨ y ∈ e))
    (badOut : ∀ z ∈ F.biUnion id, z ∉ X∪Y →
      ∀ x ∈ X, ∀ y ∈ Y, ¬ (∀ e ∈ F, x ∈ e ∨ y ∈ e ∨ z ∈ e)) :
    Nonempty (CoreShape X Y F) ∨ Nonempty (CoreShape Y X F) := by
  classical
  obtain ⟨A,B,C,ab,ac,bc,rfl⟩ := card_eq_three.mp three
  let F : Family V := {A,B,C}
  have ha : A ∈ F := by simp [F]
  have hb : B ∈ F := by simp [F]
  have hc : C ∈ F := by simp [F]
  have sa := size A ha
  have sb := size B hb
  have sc := size C hc
  have hull : F.biUnion id = A∪B∪C := by simp [F,union_assoc]
  change X∪Y ⊆ F.biUnion id at cover
  rw [hull] at cover
  by_cases dAB : Disjoint A B
  · by_cases dAC : Disjoint A C
    · by_cases dBC : Disjoint B C
      · have nine : (A∪B∪C).card = 9 := by
          rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dAC,dBC⟩),
            card_union_of_disjoint dAB,sa,sb,sc]
        have eight : (X∪Y).card = 8 := by rw [card_union_of_disjoint xy,cx,cy]
        have spare : ((A∪B∪C) \ (X∪Y)).card = 1 := by rw [card_sdiff cover,nine,eight]
        obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((A∪B∪C) \ (X∪Y)).card by omega)
        obtain ⟨zU,zout⟩ := mem_sdiff.mp hz
        have exactU := (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨zU,cover⟩)
          (by rw [card_insert_of_not_mem zout,eight,nine])).symm
        have build (A' B' C' : Finset V) (eF : F = {A',B',C'})
            (sA : A'.card = 3) (sB : B'.card = 3) (dis : Disjoint A' B')
            (za : z ∉ A') (zb : z ∉ B') (zc : z ∈ C') : False := by
          have all : A'∪B'∪C' = insert z (X∪Y) := by
            calc
              _ = F.biUnion id := by simp [eF,union_assoc]
              _ = _ := hull.trans exactU
          obtain ⟨x,hx,y,hy,hit⟩ := ninth_outside cx cy sA sB dis za zb zc all
          apply badOut z (hull.symm ▸ zU) zout x hx y hy
          change ∀ e ∈ F, x ∈ e ∨ y ∈ e ∨ z ∈ e
          rw [eF]
          exact hit
        apply False.elim
        rcases mem_union.mp zU with z12|z3
        · rcases mem_union.mp z12 with z1|z2
          · exact build B C A (by ext e; simp [F]; tauto) sb sc dBC
              (disjoint_left.mp dAB z1) (disjoint_left.mp dAC z1) z1
          · exact build A C B (by ext e; simp [F]; tauto) sa sc dAC
              (disjoint_left.mp dAB.symm z2) (disjoint_left.mp dBC z2) z2
        · exact build A B C rfl sa sb dAB (disjoint_left.mp dAC.symm z3)
            (disjoint_left.mp dBC.symm z3) z3
      · have eq : ({B,C,A} : Family V) = {A,B,C} := by ext; simp; tauto
        rw [← eq]
        exact repeated_rows cx cy xy sb sc sa (by
          simpa [union_comm,union_assoc,union_left_comm] using cover) dBC (by rw [eq]; exact badPair)
    · have eq : ({A,C,B} : Family V) = {A,B,C} := by ext; simp; tauto
      rw [← eq]
      exact repeated_rows cx cy xy sa sc sb (by
        simpa [union_comm,union_assoc,union_left_comm] using cover) dAC (by rw [eq]; exact badPair)
  · exact repeated_rows cx cy xy sa sb sc cover dAB badPair

end SparseTuran.LargeStructure
