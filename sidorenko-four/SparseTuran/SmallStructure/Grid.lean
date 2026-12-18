import SparseTuran.Reduction.Capacity
import SparseTuran.PackingSmall.Slots

namespace SparseTuran.SmallStructure
open Finset Hypergraph PackingSmall
variable {V : Type*} [DecidableEq V]

/-- Number the four edges through s, then number the three points other than
s in each chosen edge. -/
structure Grid (H : Hypergraph V) (s : V) where
  lines : Fin 4 ≃ ↥(H.pencil s)
  places : (i : Fin 4) → Fin 3 ≃ ↥((lines i).val.erase s)

noncomputable def grid (H : Hypergraph V) {s : V} (d : H.degree s = 4) (u : Uniform H.edges 4) :
    Grid H s := by
  let lines := (Finset.equivFinOfCardEq d).symm
  refine ⟨lines,fun i => (Finset.equivFinOfCardEq ?_).symm⟩
  have p := mem_filter.mp (lines i).property
  rw [card_erase_of_mem p.2,u _ p.1]

namespace Grid
variable {H : Hypergraph V} {s : V} (g : Grid H s)

def edge (i : Fin 4) : Finset V := (g.lines i).val
def point (p : Slot) : V := (g.places p.1 p.2).val

theorem edge_mem (i : Fin 4) : g.edge i ∈ H.pencil s := (g.lines i).property

theorem has_center (i : Fin 4) : s ∈ g.edge i := (mem_filter.mp (g.edge_mem i)).2

theorem point_mem (u : Slot) : g.point u ∈ (g.edge u.1).erase s := (g.places u.1 u.2).property

theorem point_in (u : Slot) : g.point u ∈ g.edge u.1 := (mem_erase.mp (g.point_mem u)).2

theorem different_center (u : Slot) : g.point u ≠ s := (mem_erase.mp (g.point_mem u)).1

theorem edge_unique : Function.Injective g.edge := fun _ _ h => g.lines.injective (Subtype.ext h)

theorem occurrence {v : V} {i : Fin 4} (h : v ∈ (g.edge i).erase s) :
    ∃ j : Fin 3, g.point (i,j) = v := by
  obtain ⟨j,eq⟩ := (g.places i).surjective ⟨v,h⟩
  exact ⟨j,congrArg Subtype.val eq⟩

theorem edges_image : univ.image g.edge = H.pencil s := by
  ext e
  constructor
  · rintro he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact g.edge_mem i
  · intro he
    obtain ⟨i,eq⟩ := g.lines.surjective ⟨e,he⟩
    exact mem_image.mpr ⟨i,mem_univ i,congrArg Subtype.val eq⟩

theorem row_unique {u v : Slot} (line : u.1=v.1) (value : g.point u = g.point v) : u=v := by
  obtain ⟨i,a⟩ := u
  obtain ⟨j,b⟩ := v
  change i=j at line
  subst j
  have : a=b := (g.places i).injective (Subtype.ext value)
  exact congrArg (Prod.mk i) this

theorem image_occurrences (I : Finset (Fin 4)) {v : V} (vs : v ≠ s) :
    ((univ.filter fun u : Slot => u.1 ∈ I ∧ g.point u = v).image (fun u => g.edge u.1)) =
    ((I.image g.edge).filter (v ∈ ·)) := by
  ext e
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    obtain ⟨hi,ev⟩ := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_image_of_mem g.edge hi,ev ▸ g.point_in u⟩
  · intro h
    obtain ⟨he,hve⟩ := mem_filter.mp h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨j,hj⟩ := g.occurrence (mem_erase.mpr ⟨vs,hve⟩)
    exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hi,hj⟩,rfl⟩

theorem slot_count (I : Finset (Fin 4)) {v : V} (vs : v ≠ s) :
    (univ.filter fun u : Slot => u.1 ∈ I ∧ g.point u = v).card =
    ((I.image g.edge).filter (v ∈ ·)).card := by
  rw [← g.image_occurrences I vs,card_image_of_injOn]
  intro u hu t ht eq
  exact g.row_unique (g.edge_unique eq) ((mem_filter.mp hu).2.2.trans (mem_filter.mp ht).2.2.symm)

theorem point_residual {C : Finset V} (pack : Packing H C) (hs : s ∈ C) (u : Slot) :
    g.point u ∈ (H.delete C).vertices :=
  pack.row_within hs (mem_image_of_mem _ (g.edge_mem u.1)) (g.point_mem u)

theorem full_core_unique {C : Finset V} {m : ℕ} (bh : HY.MixedBound V) (w : Witness m H)
    (_pack : Packing H C) (hs : s ∈ C) {u t : Slot} (degree : (H.delete C).degree (g.point u) = 3)
    (value : g.point u = g.point t) : u = t := by
  let v := g.point u
  have cap := star_capacity (H:=H) hs v
  have deg : (H.delete C).degree v = 3 := degree
  have upper := degree_le_four bh w (H.contained _ (mem_filter.mp (g.edge_mem u.1)).1 (g.point_in u))
  change H.degree v ≤ 4 at upper
  have card : ((H.pencil s).filter (v ∈ ·)).card ≤ 1 := by omega
  have same := card_le_one.mp card (g.edge u.1) (mem_filter.mpr ⟨g.edge_mem _,g.point_in u⟩)
    (g.edge t.1) (mem_filter.mpr ⟨g.edge_mem _,by change g.point u ∈ g.edge t.1; rw [value]; exact g.point_in t⟩)
  exact g.row_unique (g.edge_unique same) value

end Grid
end SparseTuran.SmallStructure
