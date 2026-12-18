import SparseTuran.SmallStructure.Slices

namespace SparseTuran.SmallStructure.Grid
open Finset Hypergraph PackingSmall HY
variable {V : Type*} [DecidableEq V] {H : Hypergraph V} {s : V} (g : Grid H s)

/-- A cubic point in another row loses one edge and gains one edge in an
exchange. The lost edge is the unique one through both original points. -/
theorem common_one {m : ℕ} {C : Finset V} (bh : MixedBound V) (w : Witness m H)
    (mx : Maximum H C) (hs : s ∈ C) (small : C.card+1=m) (u t : Slot)
    (diff : u.1 ≠ t.1) (du : (H.delete C).degree (g.point u)=3)
    (dt : (H.delete C).degree (g.point t)=3) :
    (((H.delete C).pencil (g.point t)) ∩ ((H.delete C).pencil (g.point u))).card=1 := by
  let R := H.delete C
  let F := g.surviving u.1
  have keep : g.edge t.1 ∈ F := mem_image_of_mem _ (mem_erase.mpr ⟨diff.symm,mem_univ _⟩)
  have gain : PackingSmall.pencil F (g.point t) = {g.edge t.1} := by
    apply Subset.antisymm
    · rw [← g.star_at_point bh w mx.1 hs t dt]
      exact filter_subset_filter _ (g.surviving_sub _)
    · exact singleton_subset_iff.mpr (mem_filter.mpr ⟨keep,g.point_in t⟩)
  have reg := g.swapped_regular bh w mx hs small u du (g.edge t.1) (mem_union_right _ keep)
      s (g.has_center _) (g.point t) (g.point_in _)
  have ds := g.surviving_center hs u
  apply codegree_one_of_exchange R.edges F (g.point u) (g.point t) (g.separate hs _) dt
    (reg.symm.trans ds) (by rw [gain,card_singleton])

theorem core_common_one {m : ℕ} {C : Finset V} (bh : MixedBound V) (w : Witness m H)
    (mx : Maximum H C) (hs : s ∈ C) (small : C.card+1=m) (u t : Slot)
    (diff : u.1 ≠ t.1) (hu : u ∈ g.coreSlots C) (ht : t ∈ g.coreSlots C) :
    (((H.delete C).cubic.pencil (g.point t)) ∩ ((H.delete C).cubic.pencil (g.point u))).card=1 := by
  have split := small_structure bh w (mx.reduction bh w) small
  have vu := (mem_filter.mp hu).2
  have vt := (mem_filter.mp ht).2
  rw [split.cubic_pencil vt,split.cubic_pencil vu]
  exact g.common_one bh w mx hs small u t diff (mem_filter.mp vu).2 (mem_filter.mp vt).2

theorem not_pure_core {m : ℕ} {C : Finset V} (bh : MixedBound V) (w : Witness m H)
    (mx : Maximum H C) (hs : s ∈ C) (small : C.card+1=m) : g.coreSlots C ≠ univ := by
  intro pure
  let Q := (H.delete C).cubic
  have hu (u : Slot) : u ∈ g.coreSlots C := pure ▸ mem_univ u
  have inQ (u : Slot) : g.point u ∈ Q.vertices := (mem_filter.mp (hu u)).2
  have split := small_structure bh w (mx.reduction bh w) small
  have sz := (small_core_sizes bh w (mx.reduction bh w) small).1
  apply pure_core_impossible_on Q.vertices Q.edges sz
    (fun e he => H.delete_uniform C w.four e (mem_filter.mp he).1) Q.contained
    (fun _ hx => split.cubic_regular hx) g.point
    (fun u t eq => g.full_core_unique bh w mx.1 hs (mem_filter.mp (inQ u)).2 eq) inQ
  intro u t diff
  have same := g.core_common_one bh w mx hs small u t diff (hu u) (hu t)
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < ((Q.pencil (g.point t)) ∩ (Q.pencil (g.point u))).card by
    change ((Q.pencil (g.point t)) ∩ (Q.pencil (g.point u))).card=1 at same
    omega)
  obtain ⟨er,eq⟩ := mem_inter.mp he
  exact ⟨e,(mem_filter.mp er).1,(mem_filter.mp eq).2,(mem_filter.mp er).2⟩

end SparseTuran.SmallStructure.Grid
