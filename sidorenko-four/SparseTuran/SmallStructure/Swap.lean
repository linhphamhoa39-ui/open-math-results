import SparseTuran.SmallStructure.Grid
import SparseTuran.Reduction.CubicPartition
import SparseTuran.PackingSmall.Rigidity

namespace SparseTuran.SmallStructure.Grid
open Finset Hypergraph PackingSmall
variable {V : Type*} [DecidableEq V] {H : Hypergraph V} {s : V} (g : Grid H s)

def surviving (i : Fin 4) : Family V := (univ.erase i).image g.edge

theorem surviving_size (i : Fin 4) : (g.surviving i).card=3 := by
  rw [surviving,card_image_of_injective _ g.edge_unique]
  simp [card_erase_of_mem]

theorem star_at_point {m : ℕ} {C : Finset V} (bh : HY.MixedBound V) (w : Witness m H)
    (p : Packing H C) (hs : s ∈ C) (u : Slot) (du : (H.delete C).degree (g.point u)=3) :
    (H.pencil s).filter (g.point u ∈ ·) = {g.edge u.1} := by
  ext e
  constructor
  · intro he
    obtain ⟨he,hit⟩ := mem_filter.mp he
    obtain ⟨i,_,rfl⟩ := mem_image.mp (g.edges_image.symm ▸ he)
    obtain ⟨j,val⟩ := g.occurrence (mem_erase.mpr ⟨g.different_center _,hit⟩)
    have same := g.full_core_unique bh w p hs du val.symm
    exact mem_singleton.mpr (congrArg (fun z : Slot => g.edge z.1) same.symm)
  · intro h
    obtain rfl := mem_singleton.mp h
    exact mem_filter.mpr ⟨g.edge_mem _,g.point_in _⟩

theorem surviving_eq {m : ℕ} {C : Finset V} (bh : HY.MixedBound V) (w : Witness m H)
    (p : Packing H C) (hs : s ∈ C) (u : Slot) (du : (H.delete C).degree (g.point u)=3) :
    (H.pencil s).filter (g.point u ∉ ·) = g.surviving u.1 := by
  have unique := g.star_at_point bh w p hs u du
  ext e
  constructor
  · intro he
    obtain ⟨he,miss⟩ := mem_filter.mp he
    obtain ⟨i,_,rfl⟩ := mem_image.mp (g.edges_image.symm ▸ he)
    have diff : i ≠ u.1 := fun eq => miss (eq ▸ g.point_in u)
    exact mem_image_of_mem g.edge (mem_erase.mpr ⟨diff,mem_univ _⟩)
  · intro he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    refine mem_filter.mpr ⟨g.edge_mem i,?_⟩
    intro hv
    have eq := mem_singleton.mp (unique ▸ mem_filter.mpr ⟨g.edge_mem i,hv⟩)
    exact (mem_erase.mp hi).1 (g.edge_unique eq)

theorem swapped_edges {m : ℕ} {C : Finset V} (bh : HY.MixedBound V) (w : Witness m H)
    (p : Packing H C) (hs : s ∈ C) (u : Slot) (du : (H.delete C).degree (g.point u)=3) :
    (H.delete (insert (g.point u) (C.erase s))).edges =
    exchanged (H.delete C).edges (g.surviving u.1) (g.point u) := by
  have del : (H.delete (C.erase s)).delete {g.point u} = H.delete (insert (g.point u) (C.erase s)) := by
    rw [delete_union,union_comm,← insert_eq]
  rw [← del]
  change ((H.delete (C.erase s)).edges.filter (fun e => Disjoint e {g.point u})) = _
  simp only [disjoint_singleton_right,p.restore_star hs,filter_union,g.surviving_eq bh w p hs u du,exchanged]

theorem swapped_max {m : ℕ} {C : Finset V} (bh : HY.MixedBound V) (w : Witness m H)
    (mx : Maximum H C) (hs : s ∈ C) (u : Slot) (du : (H.delete C).degree (g.point u)=3) :
    Maximum H (insert (g.point u) (C.erase s)) := by
  obtain ⟨hv,out⟩ := mem_sdiff.mp (g.point_residual mx.1 hs u)
  have newV : g.point u ∈ (H.delete (C.erase s)).vertices :=
    mem_sdiff.mpr ⟨hv,fun h => out (mem_of_mem_erase h)⟩
  apply mx.exchange hs newV _ (degree_le_four bh w hv)
  rw [mx.1.restored_degree hs,du,g.star_at_point bh w mx.1 hs u du]
  simp

theorem surviving_sub (i : Fin 4) : g.surviving i ⊆ H.pencil s := by
  intro e he
  obtain ⟨j,_,rfl⟩ := mem_image.mp he
  exact g.edge_mem j

theorem separate {C : Finset V} (hs : s ∈ C) (i : Fin 4) : Disjoint (H.delete C).edges (g.surviving i) := by
  apply disjoint_left.mpr
  intro e he hf
  exact disjoint_left.mp (mem_filter.mp he).2 (mem_filter.mp (g.surviving_sub i hf)).2 hs

theorem surviving_center {C : Finset V} (hs : s ∈ C) (u : Slot) :
    (PackingSmall.pencil (exchanged (H.delete C).edges (g.surviving u.1) (g.point u)) s).card=3 := by
  have eq : PackingSmall.pencil (exchanged (H.delete C).edges (g.surviving u.1) (g.point u)) s =
       g.surviving u.1 := by
    ext e
    constructor
    · intro he
      obtain ⟨he,se⟩ := mem_filter.mp he
      rcases mem_union.mp he with h|h
      · exact False.elim (disjoint_left.mp (mem_filter.mp (mem_filter.mp h).1).2 se hs)
      · exact h
    · intro he
      exact mem_filter.mpr ⟨mem_union_right _ he,(mem_filter.mp (g.surviving_sub _ he)).2⟩
  rw [eq,g.surviving_size]

theorem swapped_regular {m : ℕ} {C : Finset V} (bh : HY.MixedBound V) (w : Witness m H)
    (mx : Maximum H C) (hs : s ∈ C) (small : C.card+1=m)
    (u : Slot) (du : (H.delete C).degree (g.point u)=3) :
    LocallyRegular (exchanged (H.delete C).edges (g.surviving u.1) (g.point u)) := by
  rw [← g.swapped_edges bh w mx.1 hs u du]
  have newMax := g.swapped_max bh w mx hs u du
  have notOld : g.point u ∉ C.erase s := fun h => (mem_sdiff.mp (g.point_residual mx.1 hs u)).2 (mem_of_mem_erase h)
  have count : (insert (g.point u) (C.erase s)).card+1=m := by
    rw [card_insert_of_not_mem notOld,card_erase_add_one hs,small]
  have st := small_structure bh w (newMax.reduction bh w) count
  exact fun _ he _ hx _ hy => st.same_degree he hx hy

end SparseTuran.SmallStructure.Grid
