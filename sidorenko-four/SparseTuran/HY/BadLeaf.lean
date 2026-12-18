import SparseTuran.HY.BadValence

namespace SparseTuran.HY
open Finset
variable {V : Type*} [DecidableEq V]

/-- A bad graph with a degree-one point consists of that point's unique
two-edge. The two endpoints are isolated together by edge criticality. -/
theorem Bad.atom_of_leaf {B : Hypergraph V} (bad : Bad B) {x : V} (xB : x ∈ B.vertices)
    (low : B.degree x ≤ 1) : Atom B := by
  obtain ⟨d,pen,sz⟩ := bad.leaf_pair xB low
  obtain ⟨de,xd⟩ := mem_filter.mp pen
  obtain ⟨a,b,_,eq⟩ := card_eq_two.mp sz
  have pair : ∃ y, d={x,y} := by
    rw [eq] at xd
    rcases mem_insert.mp xd with rfl|h
    · exact ⟨b,eq⟩
    · exact ⟨a,by rw [mem_singleton.mp h,eq,pair_comm]⟩
  obtain ⟨y,form⟩ := pair
  have xp := pencil_single_of_degree_le_one de xd low
  have yp : B.pencil y = {d} := by rw [form] at de ⊢; exact bad.critical.pendant_pair de low
  have uniqueEdge (g : Finset V) (hg : g∈B.edges) (z : V) (zd : z∈d) (zg : z∈g) : g=d := by
    rw [form] at zd
    rcases mem_insert.mp zd with rfl|v
    · exact mem_singleton.mp (xp ▸ (mem_filter.mpr ⟨hg,zg⟩ : g∈B.pencil z))
    · rw [mem_singleton.mp v] at zg
      exact mem_singleton.mp (yp ▸ (mem_filter.mpr ⟨hg,zg⟩ : g∈B.pencil y))
  have const : EdgeConstant B (·∈d) := by
    intro g hg u hu v hv
    exact ⟨fun ud => uniqueEdge g hg u ud hu ▸ hv,fun vd => uniqueEdge g hg v vd hv ▸ hu⟩
  have pts : B.vertices=d := Subset.antisymm
    (fun z zv => (bad.connected _ const x xB z zv).mp xd) (B.contained _ de)
  refine ⟨d,sz,pts,Subset.antisymm ?_ (singleton_subset_iff.mpr de)⟩
  intro g hg
  obtain ⟨z,zg⟩ := B.nonempty _ hg
  exact mem_singleton.mpr (uniqueEdge g hg z (pts ▸ B.contained _ hg zg) zg)

end SparseTuran.HY
