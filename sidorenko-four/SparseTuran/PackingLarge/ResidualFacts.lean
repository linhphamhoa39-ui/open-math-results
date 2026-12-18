import SparseTuran.PackingLarge.Charts
import SparseTuran.Reduction.Detach

namespace SparseTuran.PackingLarge

open Finset Matching LargeStructure
variable {V : Type*} [DecidableEq V]

@[simp] theorem own_verts (f : Fin w ↪ V) (x : BitVec w) (i : Fin w) :
    f i ∈ verts f x ↔ x.getLsbD i = true := by simp

theorem verts_injective (f : Fin w ↪ V) : Function.Injective (verts f) := by
  intro x y h
  apply BitVec.eq_of_getLsbD_eq
  intro n hn
  let i : Fin w := ⟨n,hn⟩
  have eq : f i ∈ verts f x ↔ f i ∈ verts f y := by rw [h]
  simp only [own_verts] at eq
  change x.getLsbD i = y.getLsbD i
  cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp_all

theorem verts_within (f : Fin w ↪ V) (x : BitVec w) : verts f x ⊆ ambient f := by
  intro u hu
  obtain ⟨i,_,rfl⟩ := (mem_verts _ _ _).1 hu
  exact (mem_ambient _ _).2 ⟨i,rfl⟩

theorem chart_pencil_count (f : Fin w ↪ V) (E : List (BitVec w)) (i : Fin w) :
    ((chartFamily f E).filter (f i ∈ ·)).card = (E.toFinset.filter (fun x => x.getLsbD i)).card := by
  let q : BitVec w ↪ Finset V := ⟨verts f,verts_injective f⟩
  have heq : chartFamily f E = E.toFinset.map q := (map_eq_image q E.toFinset).symm
  rw [heq,filter_map,card_map]
  congr 1
  ext x
  simp only [mem_filter,Function.comp_apply]
  exact and_congr_right' (own_verts f x i)

theorem core_label_within {R : Hypergraph V} {m : ℕ} (k : Decomposition R m) (i : Fin 9) :
    k.label i ∈ R.vertices := k.vertices ▸ mem_union_left _ (mem_image_of_mem _ (mem_univ i))

theorem special_degree {R : Hypergraph V} {m : ℕ} (k : Decomposition R m)
    (i : Fin 9) (h : (3 : BitVec 9).getLsbD i = true) : 3 ≤ R.degree (k.label i) := by
  have sub : (chartFamily k.label coreEdges).filter (k.label i ∈ ·) ⊆ R.pencil (k.label i) := by
    intro e he
    obtain ⟨hm,hv⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨k.edges ▸ mem_union_left _ ((coreFamily_chart k.label).symm ▸ hm),hv⟩
  have c := card_le_card sub
  rw [chart_pencil_count] at c
  have n : (coreEdges.toFinset.filter (fun x => x.getLsbD i)).card = 3 := by
    fin_cases i <;> first | decide | contradiction
  exact n ▸ c

theorem component_isolated {R : Hypergraph V} {m : ℕ} (k : Decomposition R m)
    {D : Family V} (hD : D ∈ k.triangles) : IsolatedModel R D := by
  refine ⟨(k.models _ hD).1,?_,?_⟩
  · intro e he
    rw [k.edges]
    exact mem_union_right _ (mem_biUnion.mpr ⟨D,hD,he⟩)
  · intro e he hn
    rw [k.edges] at he
    rcases mem_union.mp he with hc|ht
    · rw [coreFamily_chart] at hc
      obtain ⟨x,_,rfl⟩ := mem_image.mp hc
      have d : Disjoint (ambient k.label) (k.triangles.biUnion ground) := by
        rw [ambient,map_eq_image]
        exact k.disjoint
      exact d.mono (verts_within _ _) (fun _ hx => mem_biUnion.mpr ⟨D,hD,hx⟩)
    · obtain ⟨E,hE,he⟩ := mem_biUnion.mp ht
      have ne : E ≠ D := fun eq => hn (eq ▸ he)
      exact (k.components hE hD ne).mono_left (fun x hx => mem_biUnion.mpr ⟨e,he,hx⟩)

theorem model_triangle {D : Family V} (h : CMModel D) (size : D.card = 3) : HY.Triangle D := by
  cases h with
  | singleton e he => simp at size
  | triangle A B C a b c ab ac bc => exact ⟨A,B,C,a,b,c,ab,ac,bc,rfl⟩

end SparseTuran.PackingLarge
