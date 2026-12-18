import SparseTuran.SmallStructure.Swap
import SparseTuran.PackingSmall.Shape

namespace SparseTuran.SmallStructure.Grid
open Finset Hypergraph PackingSmall Matching HY
variable {V : Type*} [DecidableEq V] {H : Hypergraph V} {s : V} (g : Grid H s)

/-- Slots belonging to the cubic part. -/
def coreSlots (C : Finset V) := univ.filter fun z : Slot => g.point z ∈ (H.delete C).cubic.vertices

noncomputable def grounds (R : Hypergraph V) : Finset (Finset V) := R.triangles.image ground

theorem grounds_disjoint (R : Hypergraph V) (four : Uniform R.edges 4) :
    (grounds R).toSet.PairwiseDisjoint id := by
  intro A ha B hb ne
  obtain ⟨D,hd,rfl⟩ := mem_image.mp ha
  obtain ⟨E,he,rfl⟩ := mem_image.mp hb
  exact triangles_apart R four hd he (fun eq => ne (congrArg ground eq))

theorem grounds_six (R : Hypergraph V) (A : Finset V) (ha : A ∈ grounds R) : A.card = 6 := by
  obtain ⟨D,hd,rfl⟩ := mem_image.mp ha
  exact (mem_triangles.mp hd).2.counts.2

theorem share_edge {R : Hypergraph V} {D : Family V} (_iso : IsolatedModel R D) (tri : Triangle D)
    {x y : V} (hx : x ∈ ground D) (hy : y ∈ ground D) : ∃ e ∈ D, x ∈ e ∧ y ∈ e := by
  let A := D.filter (x ∈ ·)
  let B := D.filter (y ∈ ·)
  have contain : A ∪ B ⊆ D := union_subset (filter_subset _ _) (filter_subset _ _)
  have := card_le_card contain
  have count := card_union_add_card_inter A B
  have d := tri.counts.1
  have a : A.card = 2 := tri.incidence hx
  have b : B.card = 2 := tri.incidence hy
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (A∩B).card by omega)
  obtain ⟨ha,hb⟩ := mem_inter.mp he
  exact ⟨e,(mem_filter.mp ha).1,(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩

theorem slice {m : ℕ} {C : Finset V} (bh : MixedBound V) (w : Witness m H)
    (mx : Maximum H C) (hs : s ∈ C) (small : C.card+1=m) (i : Fin 4)
    (hit : (g.coreSlots C ∩ row i).Nonempty) :
    ∃ p : SlicePartition (triangleSlots (g.coreSlots C) i) g.point,
      p.blocks ⊆ grounds (H.delete C) := by
  let R := H.delete C
  let K := g.coreSlots C
  let P := triangleSlots K i
  let F := g.surviving i
  obtain ⟨u,hu⟩ := hit
  obtain ⟨core,line⟩ := mem_inter.mp hu
  have ui : u.1=i := (mem_filter.mp line).2
  subst i
  let q := g.point u
  have dq : R.degree q=3 := (mem_filter.mp (mem_filter.mp core).2).2
  have regular := g.swapped_regular bh w mx hs small u dq
  have split : CubicOrTriangle R := small_structure bh w (mx.reduction bh w) small
  have out (z : Slot) (hz : z ∈ P) : z.1 ≠ u.1 ∧ g.point z ∉ R.cubic.vertices := by
    change z ∈ (row u.1)ᶜ \ K at hz
    simpa [row,K,coreSlots] using hz
  have old (A : Finset V) (ha : A ∈ grounds R) (v : V) (hv : v ∈ A) : R.degree v = 2 := by
    obtain ⟨D,hd,rfl⟩ := mem_image.mp ha
    obtain ⟨iso,tri⟩ := mem_triangles.mp hd
    exact degree_on_triangle iso tri hv
  apply slice_of_regular_exchange R.edges F (grounds R) q s P g.point
    (g.separate hs u.1) regular (g.surviving_center hs u) (grounds_six R)
    (grounds_disjoint R (H.delete_uniform C w.four))
  · intro z hz
    have vr : g.point z ∈ R.vertices := g.point_residual mx.1 hs z
    rw [split.vertex_union] at vr
    obtain ⟨D,hd,xd⟩ := mem_biUnion.mp ((mem_union.mp vr).resolve_left (out z hz).2)
    exact ⟨ground D,mem_image_of_mem _ hd,xd⟩
  · intro z hz
    exact ⟨g.edge z.1,mem_image_of_mem _ (mem_erase.mpr ⟨(out z hz).1,mem_univ _⟩),
      g.has_center _,g.point_in z⟩
  · intro A ha x hx y hy
    obtain ⟨D,hd,rfl⟩ := mem_image.mp ha
    obtain ⟨iso,tri⟩ := mem_triangles.mp hd
    obtain ⟨e,he,hx,hy⟩ := share_edge iso tri hx hy
    refine ⟨e,iso.sub he,?_,hx,hy⟩
    intro qe
    have dig := degree_on_triangle iso tri (mem_biUnion.mpr ⟨e,he,qe⟩)
    omega
  · intro A ha v hv
    have dv := old A ha v hv
    refine ⟨dv,disjoint_left.mpr ?_⟩
    intro e ve qe
    obtain ⟨he,ve⟩ := mem_filter.mp ve
    have eq := split.same_degree he ve (mem_filter.mp qe).2
    omega
  · intro A ha v hv
    have dv := old A ha v hv
    have vs : v ≠ s := by
      obtain ⟨D,hd,rfl⟩ := mem_image.mp ha
      have vr := ground_subset (mem_triangles.mp hd).1.sub hv
      exact fun eq => (mem_sdiff.mp vr).2 (eq ▸ hs)
    have vc : v ∉ R.cubic.vertices := fun h => by have := (mem_filter.mp h).2; omega
    have same : P.filter (fun z => g.point z = v) =
        univ.filter (fun z : Slot => z.1 ∈ univ.erase u.1 ∧ g.point z = v) := by
      ext z
      by_cases eq : g.point z=v
      · simp [P,triangleSlots,K,coreSlots,row,eq,vc,R] at *
      · simp [eq]
    rw [same]
    exact g.slot_count (univ.erase u.1) vs

theorem shapes {m : ℕ} {C : Finset V} (bh : MixedBound V) (w : Witness m H)
    (mx : Maximum H C) (hs : s ∈ C) (small : C.card+1=m) :
    g.coreSlots C = ∅ ∨ g.coreSlots C = univ ∨ ∃ a b : Fin 4, a ≠ b ∧ g.coreSlots C = row a ∪ row b :=
  remaining_shapes (g.coreSlots C) g.point (grounds (H.delete C))
    (grounds_disjoint _ (H.delete_uniform C w.four)) (grounds_six _) (g.slice bh w mx hs small)

end SparseTuran.SmallStructure.Grid
