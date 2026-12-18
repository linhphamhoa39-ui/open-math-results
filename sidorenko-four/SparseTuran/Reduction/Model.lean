import SparseTuran.Reduction.Triangle
import SparseTuran.LargeStructure.Components

namespace SparseTuran
open Finset Hypergraph Matching HY LargeStructure
variable {V : Type*} [DecidableEq V]

theorem HY.Triangle.counts {D : Family V} (tri : Triangle D) : D.card = 3 ∧ (ground D).card = 6 := by
  have model := tri.model
  obtain ⟨a,b,c,sa,sb,sc,ab,ac,bc,ed⟩ := tri
  have six : (ground D).card = 6 := by
    rw [ed,triangle_ground,card_union_of_disjoint (disjoint_union_left.mpr ⟨ac,bc⟩),
      card_union_of_disjoint ab,sa,sb,sc]
  rcases model_sizes model with bad|good
  · omega
  · exact good

theorem Matching.IsolatedModel.pencil_eq {H : Hypergraph V} {D : Family V}
    (iso : IsolatedModel H D) {x : V} (hx : x ∈ ground D) :
    H.pencil x = D.filter (x ∈ ·) := by
  ext e
  constructor
  · intro h
    obtain ⟨he,hx'⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨?_,hx'⟩
    by_contra hm
    exact disjoint_left.mp (iso.separated _ he hm) hx' hx
  · intro h
    exact mem_filter.mpr ⟨iso.sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩

theorem HY.Triangle.incidence {D : Family V} (tri : Triangle D) {x : V} (hx : x ∈ ground D) :
    (D.filter (x ∈ ·)).card = 2 := by
  obtain ⟨num,_⟩ := tri.counts
  obtain ⟨a,b,c,sa,sb,sc,ab,ac,bc,rfl⟩ := tri
  let i := a ∪ b
  let j := a ∪ c
  let k := b ∪ c
  change ({i,j,k} : Family V).card = 3 at num
  have two (t u : Finset V) : ({t,u} : Family V).card ≤ 2 := by simpa using card_insert_le t {u}
  have ij : i ≠ j := by intro h; simp [h] at num; have := two j k; omega
  have ik : i ≠ k := by
    intro h
    rw [h] at num
    have eq : ({k,j,k} : Family V) = {j,k} := by ext; simp
    rw [eq] at num
    have := two j k
    omega
  have jk : j ≠ k := by intro h; simp [h] at num; have := two i k; omega
  rw [triangle_ground] at hx
  change (({i,j,k} : Family V).filter (x ∈ ·)).card = 2
  rcases mem_union.mp hx with hab|hc
  · rcases mem_union.mp hab with ha|hb
    · have hb := disjoint_left.mp ab ha
      have hc := disjoint_left.mp ac ha
      have hi : x ∈ i := mem_union_left _ ha
      have hj : x ∈ j := mem_union_left _ ha
      have hk : x ∉ k := by simp [k,hb,hc]
      simp [filter_insert,filter_singleton,hi,hj,hk,ij]
    · have ha := disjoint_left.mp ab.symm hb
      have hc := disjoint_left.mp bc hb
      have hi : x ∈ i := mem_union_right _ hb
      have hj : x ∉ j := by simp [j,ha,hc]
      have hk : x ∈ k := mem_union_left _ hb
      simp [filter_insert,filter_singleton,hi,hj,hk,ik]
  · have ha := disjoint_left.mp ac.symm hc
    have hb := disjoint_left.mp bc.symm hc
    have hi : x ∉ i := by simp [i,ha,hb]
    have hj : x ∈ j := mem_union_right _ hc
    have hk : x ∈ k := mem_union_right _ hc
    simp [filter_insert,filter_singleton,hi,hj,hk,jk]

end SparseTuran
