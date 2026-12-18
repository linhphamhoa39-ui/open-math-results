import SparseTuran.Reduction.Rows

namespace SparseTuran.Hypergraph
open Finset
variable {V : Type*} [DecidableEq V]

/-- The residual edges through v and the edges through both v and a chosen
centre are disjoint subfamilies of the original pencil at v. -/
theorem star_capacity {H : Hypergraph V} {C : Finset V} {s : V} (hs : s ∈ C) (v : V) :
    (H.delete C).degree v + ((H.pencil s).filter (v ∈ ·)).card ≤ H.degree v := by
  let A := (H.delete C).pencil v
  let B := (H.pencil s).filter (v ∈ ·)
  have d : Disjoint A B := by
    apply disjoint_left.mpr
    intro e a b
    exact disjoint_left.mp (mem_filter.mp (mem_filter.mp a).1).2
      (mem_filter.mp (mem_filter.mp b).1).2 hs
  have sub : A ∪ B ⊆ H.pencil v := union_subset (H.pencil_delete_subset C v)
    (fun _ he => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩)
  have count := card_le_card sub
  rw [card_union_of_disjoint d] at count
  exact count

theorem Packing.capacity {H : Hypergraph V} {C : Finset V} (_p : Packing H C) {s : V}
    (hs : s ∈ C) (v : V) :
    (H.delete C).degree v + ((H.rows s).filter (v ∈ ·)).card ≤ H.degree v := by
  have sub : (H.rows s).filter (v ∈ ·) ⊆
      ((H.pencil s).filter (v ∈ ·)).image (·.erase s) := by
    intro f hf
    obtain ⟨hf,hv⟩ := mem_filter.mp hf
    obtain ⟨e,he,rfl⟩ := mem_image.mp hf
    exact mem_image_of_mem _ (mem_filter.mpr ⟨he,(mem_erase.mp hv).2⟩)
  have bound := (card_le_card sub).trans card_image_le
  exact (Nat.add_le_add_left bound _).trans (star_capacity hs v)

theorem Packing.restored_degree {H : Hypergraph V} {C : Finset V} (p : Packing H C)
    {s : V} (hs : s ∈ C) (q : V) :
    (H.delete (C.erase s)).degree q = (H.delete C).degree q + ((H.pencil s).filter (q ∈ ·)).card := by
  have d : Disjoint ((H.delete C).pencil q) ((H.pencil s).filter (q ∈ ·)) := by
    apply disjoint_left.mpr
    intro e a b
    exact disjoint_left.mp (mem_filter.mp (mem_filter.mp a).1).2
      (mem_filter.mp (mem_filter.mp b).1).2 hs
  change (((H.delete (C.erase s)).edges).filter (q ∈ ·)).card = _
  rw [p.restore_star hs,filter_union]
  exact card_union_of_disjoint d

end SparseTuran.Hypergraph
