import SparseTuran.Reduction.Residual

namespace SparseTuran.Hypergraph
open Finset
variable {V : Type*} [DecidableEq V]

/-- No edge through one centre can pass through another. -/
structure Packing (H : Hypergraph V) (C : Finset V) : Prop where
  within : C ⊆ H.vertices
  four : ∀ x ∈ C, H.degree x = 4
  apart : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (H.pencil x) (H.pencil y)

def Maximum (H : Hypergraph V) (C : Finset V) : Prop :=
  Packing H C ∧ ∀ D, Packing H D → D.card ≤ C.card

theorem maximum_exists (H : Hypergraph V) : ∃ C, Maximum H C := by
  classical
  let A := H.vertices.powerset.filter (Packing H)
  have empty : Packing H ∅ := ⟨empty_subset _,by simp,by simp⟩
  have nonempty : A.Nonempty := ⟨∅,mem_filter.mpr ⟨by simp,empty⟩⟩
  obtain ⟨C,hC,larger⟩ := exists_max_image A card nonempty
  exact ⟨C,(mem_filter.mp hC).2,fun D hd => larger D (mem_filter.mpr ⟨mem_powerset.mpr hd.within,hd⟩)⟩

theorem pencil_delete_subset (H : Hypergraph V) (C : Finset V) (x : V) :
    (H.delete C).pencil x ⊆ H.pencil x :=
  fun _ he => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩

theorem degree_delete_le (H : Hypergraph V) (C : Finset V) (x : V) :
    (H.delete C).degree x ≤ H.degree x := card_le_card (H.pencil_delete_subset C x)

theorem pencil_delete_eq {H : Hypergraph V} {x : V} {C : Finset V}
    (apart : ∀ y ∈ C, Disjoint (H.pencil x) (H.pencil y)) :
    (H.delete C).pencil x = H.pencil x := by
  apply Subset.antisymm (H.pencil_delete_subset C x)
  intro e he
  obtain ⟨he,hx⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨he,disjoint_left.mpr ?_⟩,hx⟩
  intro y hy hyc
  exact disjoint_left.mp (apart y hyc) (mem_filter.mpr ⟨he,hx⟩) (mem_filter.mpr ⟨he,hy⟩)

theorem Packing.subset {H : Hypergraph V} {C D : Finset V} (p : Packing H C) (d : D ⊆ C) :
    Packing H D := ⟨d.trans p.within,fun _ h => p.four _ (d h),
      fun _ h _ k => p.apart _ (d h) _ (d k)⟩

theorem Packing.exact_size {H : Hypergraph V} {C : Finset V} (p : Packing H C) :
    (H.delete C).edges.card + 4*C.card = H.edges.card := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert x C hx ih =>
    have smaller : C ⊆ insert x C := subset_insert _ _
    have hp := ih (p.subset smaller)
    have pen : (H.delete C).pencil x = H.pencil x :=
      pencil_delete_eq (fun y hy => p.apart x (mem_insert_self ..) y (smaller hy) (by
        intro h; exact hx (h ▸ hy)))
    have d : (H.delete C).degree x = 4 := by
      change ((H.delete C).pencil x).card = 4
      rw [pen]
      exact p.four _ (mem_insert_self ..)
    have del : (H.delete C).delete {x} = H.delete (insert x C) := by rw [delete_union,union_comm,← insert_eq]
    have hs := (H.delete C).singleton_size x
    rw [del,d] at hs
    rw [card_insert_of_not_mem hx]
    omega

theorem Packing.insert_of_retained {H : Hypergraph V} {C : Finset V} (p : Packing H C) {x : V}
    (hx : x ∈ (H.delete C).vertices) (d : (H.delete C).degree x = 4) (old : H.degree x ≤ 4) :
    Packing H (insert x C) := by
  have px : (H.delete C).pencil x = H.pencil x :=
    eq_of_subset_of_card_le (H.pencil_delete_subset C x) (show H.degree x ≤ (H.delete C).degree x by omega)
  have four : H.degree x = 4 := by simpa [degree,px] using d
  have clear (y : V) (hy : y ∈ C) : Disjoint (H.pencil x) (H.pencil y) := by
    apply disjoint_left.mpr
    intro e he hye
    rw [← px] at he
    exact disjoint_left.mp (mem_filter.mp (mem_filter.mp he).1).2 (mem_filter.mp hye).2 hy
  refine ⟨insert_subset (mem_sdiff.mp hx).1 p.within,?_,?_⟩
  · intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact four
    · exact p.four _ hy
  · intro y hy z hz ne
    by_cases ey : y = x
    · have nz : z ≠ x := fun ez => ne (ey.trans ez.symm)
      rw [ey]
      exact clear z ((mem_insert.mp hz).resolve_left nz)
    have cy := (mem_insert.mp hy).resolve_left ey
    by_cases ez : z = x
    · rw [ez]; exact (clear y cy).symm
    exact p.apart y cy z ((mem_insert.mp hz).resolve_left ez) ne

theorem Maximum.reduction (bh : HY.MixedBound V) {H : Hypergraph V} {m : ℕ} (w : Witness m H)
    {C : Finset V} (max : Maximum H C) : Reduction H C := by
  refine ⟨max.1.within,?_,max.1.exact_size.le⟩
  intro x hx
  by_contra! high
  have ub := degree_le_four bh w (mem_sdiff.mp hx).1
  have mon := H.degree_delete_le C x
  have pack := max.1.insert_of_retained hx (by omega) ub
  have bound := max.2 _ pack
  rw [card_insert_of_not_mem (mem_sdiff.mp hx).2] at bound
  omega

theorem Maximum.exchange {H : Hypergraph V} {C : Finset V} (max : Maximum H C)
    {s q : V} (hs : s ∈ C) (hq : q ∈ (H.delete (C.erase s)).vertices)
    (four : (H.delete (C.erase s)).degree q = 4) (cap : H.degree q ≤ 4) :
    Maximum H (insert q (C.erase s)) := by
  have pack := (max.1.subset (erase_subset s C)).insert_of_retained hq four cap
  refine ⟨pack,?_⟩
  rw [card_insert_of_not_mem (mem_sdiff.mp hq).2,card_erase_add_one hs]
  exact max.2

end SparseTuran.Hypergraph
