import SparseTuran.PackingSmall.Slots
import SparseTuran.PackingSmall.Exchange

namespace SparseTuran.PackingSmall

open Finset

variable {V : Type*} [DecidableEq V]

/-- A convenient edge-local consequence of regular connected components. -/
def LocallyRegular (G : Finset (Finset V)) : Prop :=
  ∀ e ∈ G, ∀ x ∈ e, ∀ y ∈ e, (pencil G x).card = (pencil G y).card

/-- Obtain the six-point partitions of the surviving triangle slots from
regularity after one swap.  The incidence hypotheses relate the literal
four-by-three slot enumeration to the restored edge family. -/
theorem slice_of_regular_exchange (R F L : Finset (Finset V)) (q s : V)
    (P : Finset Slot) (f : Slot → V)
    (separate : Disjoint R F) (regular : LocallyRegular (exchanged R F q))
    (center : (pencil (exchanged R F q) s).card = 3)
    (six : ∀ T ∈ L, T.card = 6) (dis : L.toSet.PairwiseDisjoint id)
    (inBlock : ∀ u ∈ P, ∃ T ∈ L, f u ∈ T)
    (incident : ∀ u ∈ P, ∃ e ∈ F, s ∈ e ∧ f u ∈ e)
    (together : ∀ T ∈ L, ∀ x ∈ T, ∀ y ∈ T,
      ∃ e ∈ R, q ∉ e ∧ x ∈ e ∧ y ∈ e)
    (original : ∀ T ∈ L, ∀ v ∈ T,
      (pencil R v).card = 2 ∧ Disjoint (pencil R v) (pencil R q))
    (slots : ∀ T ∈ L, ∀ v ∈ T, (P.filter (fun u => f u = v)).card = (pencil F v).card) :
    ∃ p : SlicePartition P f, p.blocks ⊆ L := by
  let touched := L.filter (fun T => (P.image f ∩ T).Nonempty)
  have within : touched ⊆ L := filter_subset _ _
  have once (T : Finset V) (ht : T ∈ touched) (v : V) (hv : v ∈ T) :
      (P.filter (fun u => f u = v)).card = 1 := by
    have hT := within ht
    obtain ⟨x,hx⟩ := (mem_filter.mp ht).2
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_inter.mp hx).1
    obtain ⟨e,he,hs,hue⟩ := incident u hu
    have en : e ∈ exchanged R F q := mem_union_right _ he
    have d := regular e en s hs (f u) hue
    obtain ⟨e',he',hq,hue',hve⟩ := together T hT (f u) (mem_inter.mp hx).2 v hv
    have en' : e' ∈ exchanged R F q := mem_union_left _ (mem_filter.mpr ⟨he',hq⟩)
    have dv := regular e' en' (f u) hue' v hve
    obtain ⟨old,apart⟩ := original T hT v hv
    rw [slots T hT v hv]
    apply triangle_point_gains_one R F q v separate old _ apart
    omega
  have component_of (u : Slot) (hu : u ∈ P) : ∃ T ∈ touched, f u ∈ T := by
    obtain ⟨T,hT,hv⟩ := inBlock u hu
    exact ⟨T,mem_filter.mpr ⟨hT,f u,mem_inter.mpr ⟨mem_image_of_mem f hu,hv⟩⟩,hv⟩
  have covered : P.image f = touched.biUnion id := by
    ext v
    constructor
    · intro h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      obtain ⟨T,hT,hv⟩ := component_of u hu
      exact mem_biUnion.mpr ⟨T,hT,hv⟩
    · intro h
      obtain ⟨T,hT,hv⟩ := mem_biUnion.mp h
      have h1 := once T hT v hv
      obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (P.filter fun u => f u = v).card by omega)
      exact mem_image.mpr ⟨u,(mem_filter.mp hu).1,(mem_filter.mp hu).2⟩
  have unique : Set.InjOn f P := by
    intro u hu v hv eqv
    obtain ⟨T,hT,hvT⟩ := component_of v hv
    obtain ⟨z,hz⟩ := card_eq_one.mp (once T hT (f v) hvT)
    have hmem (x : Slot) (hx : x ∈ P) (h : f x = f v) : x = z := by
      apply mem_singleton.mp
      rw [← hz]
      exact mem_filter.mpr ⟨hx,h⟩
    exact (hmem u hu eqv).trans (hmem v hv rfl).symm
  exact ⟨⟨touched,fun T ht => six T (within ht),fun _ hx _ hy hn =>
    dis (within hx) (within hy) hn,covered,unique⟩,within⟩

end SparseTuran.PackingSmall
