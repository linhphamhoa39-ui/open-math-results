import SparseTuran.HY.Terminal.Types

namespace SparseTuran.HY.Terminal

open Finset

variable {V : Type*} [DecidableEq V]

def TerminalType (H : Hypergraph V) := ∀ x ∈ H.vertices,
  (triples H x).card = 2 ∧ (quads H x).card = 1

theorem lost_pair (H : Hypergraph V) (x y : V) :
    lost H {x,y} = H.pencil x ∪ H.pencil y := by
  ext e
  simp [lost,Hypergraph.delete,Hypergraph.pencil,disjoint_insert_right,disjoint_singleton_right]
  tauto

/-- In the terminal regular case, non-neighbors at the two ends of a
two-triple path would pay for a two-vertex transversal lift. -/
theorem adjacent_across_triples {H : Hypergraph V} (fail : MinimalFailure H) (lin : Linear H)
    (sz : LegalSizes H) (types : TerminalType H) {u x y : V} {e f : Finset V}
    (ex : e ∈ triples H u) (fx : f ∈ triples H u) (ne : e ≠ f)
    (xe : x ∈ e) (yf : y ∈ f) (xu : x ≠ u) (yu : y ≠ u) :
    ∃ g ∈ H.edges, x ∈ g ∧ y ∈ g := by
  classical
  have he := (mem_filter.mp (mem_filter.mp ex).1).1
  have hf := (mem_filter.mp (mem_filter.mp fx).1).1
  have eu := (mem_filter.mp (mem_filter.mp ex).1).2
  have fu := (mem_filter.mp (mem_filter.mp fx).1).2
  have uv := H.contained e he eu
  have xv := H.contained e he xe
  have yv := H.contained f hf yf
  by_contra! no
  have xy : x ≠ y := fun eq => no e he xe (eq ▸ xe)
  have dis : Disjoint (H.pencil x) (H.pencil y) := by
    apply disjoint_left.mpr
    intro g gx gy
    exact no g (mem_filter.mp gx).1 (mem_filter.mp gx).2 (mem_filter.mp gy).2
  have ts := types u uv
  have tr : triples H u = {e,f} := (eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨ex,singleton_subset_iff.mpr fx⟩)
    (by rw [ts.1]; simp [ne])).symm
  have ok : ∀ g ∈ (H.delete {x,y}).pencil u, g.card = 4 := by
    intro g hg
    obtain ⟨gH,ug⟩ := mem_filter.mp hg
    have ⟨edge,apart⟩ := mem_filter.mp gH
    rcases sz g edge with three|four
    · have inT : g ∈ triples H u := mem_filter.mpr ⟨mem_filter.mpr ⟨edge,ug⟩,three⟩
      rw [tr] at inT
      rcases mem_insert.mp inT with rfl|h
      · exact (disjoint_left.mp apart xe (by simp)).elim
      · obtain rfl := mem_singleton.mp h
        exact (disjoint_left.mp apart yf (by simp)).elim
    · exact four
  have wsum : edgeSum (lost H {x,y}) = 32 := by
    rw [lost_pair,edgeSum,sum_union dis]
    change edgeSum (H.pencil x) + edgeSum (H.pencil y) = 32
    rw [pencil_weight sz,pencil_weight sz,(types x xv).1,(types x xv).2,
      (types y yv).1,(types y yv).2]
  have used : ({x,y} ∪ {u} : Finset V) = {x,y,u} := by ext v; simp
  apply forbid_quad_shrinks fail lin sz {x,y} {u}
    (by rw [used]; exact insert_subset_iff.mpr ⟨xv,insert_subset_iff.mpr
      ⟨yv,singleton_subset_iff.mpr uv⟩⟩) (by simp) (single_point H _ u)
    (by simpa only [mem_singleton,forall_eq] using ok)
  rw [wsum,used]
  simp [xy,xu,yu,ts.2]

end SparseTuran.HY.Terminal
