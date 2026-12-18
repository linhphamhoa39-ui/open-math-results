import SparseTuran.PackingLarge.Projection
import SparseTuran.LargeStructure.Structure

namespace SparseTuran.PackingLarge

open Finset Matching LargeStructure
variable {V : Type*} [DecidableEq V]

def chartFamily (f : Fin w ↪ V) (edges : List (BitVec w)) : Family V :=
  edges.toFinset.image (verts f)

theorem coreFamily_chart (f : Fin 9 ↪ V) : coreFamily f = chartFamily f coreEdges := by
  have h1 : indices (29 : BitVec 9) = {0,2,3,4} := by decide
  have h2 : indices (480 : BitVec 9) = {5,6,7,8} := by decide
  have h3 : indices (99 : BitVec 9) = {0,1,5,6} := by decide
  have h4 : indices (387 : BitVec 9) = {0,1,7,8} := by decide
  have h5 : indices (30 : BitVec 9) = {1,2,3,4} := by decide
  simp only [coreFamily,chartFamily,coreEdges,List.toFinset_cons,List.toFinset_nil,image_insert,image_empty,verts,h1,h2,h3,h4,h5,map_insert,map_singleton]
  rw [insert_comm (f 0) (f 1),insert_comm (f 0) (f 1)]
  rfl

theorem triangle_chart {D : Family V} (m : CMModel D) (size : D.card = 3) :
    ∃ f : Fin 6 ↪ V, ground D = ambient f ∧ D = chartFamily f triangleEdges := by
  cases m with
  | singleton e he => simp at size
  | triangle A B C as bs cs ab ac bc =>
    obtain ⟨a,b,_,hA⟩ := card_eq_two.mp as
    obtain ⟨c,d,_,hB⟩ := card_eq_two.mp bs
    obtain ⟨e,g,_,hC⟩ := card_eq_two.mp cs
    let F : Fin 6 → V := ![a,b,c,d,e,g]
    have six : (univ : Finset (Fin 6)) = {0,1,2,3,4,5} := by decide
    have rng : univ.image F = A ∪ B ∪ C := by
      rw [six,hA,hB,hC]
      ext x
      simp [F]
      tauto
    have inj : Function.Injective F := by
      have sz : (univ.image F).card = (univ : Finset (Fin 6)).card := by
        rw [rng,card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨ac,bc⟩),
          card_union_of_disjoint ab,as,bs,cs]
        decide
      exact fun i j => injOn_of_card_image_eq sz (mem_univ i) (mem_univ j)
    let f : Fin 6 ↪ V := ⟨F,inj⟩
    refine ⟨f,?_,?_⟩
    · rw [triangle_ground,ambient,map_eq_image]
      exact rng.symm
    · have h1 : indices (15 : BitVec 6) = {0,1,2,3} := by decide
      have h2 : indices (51 : BitVec 6) = {0,1,4,5} := by decide
      have h3 : indices (60 : BitVec 6) = {2,3,4,5} := by decide
      rw [hA,hB,hC]
      simp only [chartFamily,triangleEdges,List.toFinset_cons,List.toFinset_nil,image_insert,image_empty,verts,h1,h2,h3,map_insert,map_singleton]
      have pairs (u v y z : V) : ({u,v} : Finset V) ∪ {y,z} = {u,v,y,z} := by
        ext x
        simp only [mem_union,mem_insert,mem_singleton]
        tauto
      simp only [pairs]
      rfl

theorem hit_chart {f : Fin w ↪ V} {E : List (BitVec w)} {t : BitVec w}
    (h : transversal E t = true) : Hits (chartFamily f E) (verts f t) := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  exact (mask_hits _ _ _).mp (of_decide_eq_true (List.all_eq_true.mp h x (List.mem_toFinset.mp hx)))

end SparseTuran.PackingLarge
