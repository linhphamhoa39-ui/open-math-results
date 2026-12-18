import SparseTuran.Reduction.CubicPart

namespace SparseTuran.Hypergraph
open Finset Matching HY LargeStructure
variable {V : Type*} [DecidableEq V]

noncomputable def triangles (R : Hypergraph V) : Finset (Family V) := by
  classical
  exact R.edges.powerset.filter fun D => IsolatedModel R D ∧ Triangle D

theorem mem_triangles {R : Hypergraph V} {D : Family V} :
    D ∈ R.triangles ↔ IsolatedModel R D ∧ Triangle D := by
  classical
  change D ∈ R.edges.powerset.filter _ ↔ _
  rw [mem_filter,mem_powerset]
  exact ⟨And.right,fun h => ⟨h.1.sub,h⟩⟩

theorem triangle_internals {R : Hypergraph V} (four : Uniform R.edges 4) {D : Family V}
    (iso : IsolatedModel R D) (tri : Triangle D) {e f : Finset V} (he : e ∈ D) (hf : f ∈ D) :
    ¬ Disjoint e f := by
  intro dis
  have within : e ∪ f ⊆ ground D := union_subset (fun _ hx => mem_biUnion.mpr ⟨e,he,hx⟩)
    (fun _ hx => mem_biUnion.mpr ⟨f,hf,hx⟩)
  have bound := card_le_card within
  rw [card_union_of_disjoint dis,four e (iso.sub he),four f (iso.sub hf),tri.counts.2] at bound
  omega

theorem triangles_apart (R : Hypergraph V) (four : Uniform R.edges 4) :
    R.triangles.toSet.PairwiseDisjoint ground := by
  intro D hd E he ne
  obtain ⟨isoD,triD⟩ := mem_triangles.mp hd
  obtain ⟨isoE,triE⟩ := mem_triangles.mp he
  apply disjoint_left.mpr
  intro x xd xe
  obtain ⟨e,hed,hxe⟩ := mem_biUnion.mp xd
  have isin : e ∈ E := Matching.IsolatedModel.mem_of_touch isoE (isoD.sub hed) hxe xe
  apply ne
  apply eq_of_subset_of_card_le _ (by rw [triD.counts.1,triE.counts.1])
  intro f hf
  obtain ⟨y,yf,ye⟩ := not_disjoint_iff.mp (triangle_internals four isoD triD hf hed)
  exact Matching.IsolatedModel.mem_of_touch isoE (isoD.sub hf) yf (mem_biUnion.mpr ⟨e,isin,ye⟩)

theorem core_disjoint_triangles (R : Hypergraph V) :
    Disjoint R.cubic.vertices (R.triangles.biUnion ground) := by
  apply disjoint_left.mpr
  intro x xc xt
  obtain ⟨D,hd,hx⟩ := mem_biUnion.mp xt
  obtain ⟨iso,tri⟩ := mem_triangles.mp hd
  have eq := degree_on_triangle iso tri hx
  have := (mem_filter.mp xc).2
  omega

theorem CubicOrTriangle.vertex_union {R : Hypergraph V} (h : CubicOrTriangle R) :
    R.vertices = R.cubic.vertices ∪ R.triangles.biUnion ground := by
  ext x
  constructor
  · intro hx
    rcases h.degrees x hx with d|d
    · obtain ⟨D,iso,tri,xd⟩ := h.double x hx d
      exact mem_union_right _ (mem_biUnion.mpr ⟨D,mem_triangles.mpr ⟨iso,tri⟩,xd⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,d⟩)
  · intro hx
    rcases mem_union.mp hx with xc|xt
    · exact (mem_filter.mp xc).1
    · obtain ⟨D,hd,xd⟩ := mem_biUnion.mp xt
      exact ground_subset (mem_triangles.mp hd).1.sub xd

theorem CubicOrTriangle.edge_union {R : Hypergraph V} (h : CubicOrTriangle R) :
    R.edges = R.cubic.edges ∪ R.triangles.biUnion id := by
  ext e
  constructor
  · intro he
    obtain ⟨x,hx⟩ := R.nonempty e he
    rcases h.degrees x (R.contained e he hx) with dx|dx
    · obtain ⟨D,iso,tri,xd⟩ := h.double x (R.contained e he hx) dx
      have eD := Matching.IsolatedModel.mem_of_touch iso he hx xd
      exact mem_union_right _ (mem_biUnion.mpr ⟨D,mem_triangles.mpr ⟨iso,tri⟩,eD⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨he,fun y hy => (h.same_degree he hy hx).trans dx⟩)
  · intro he
    rcases mem_union.mp he with hc|ht
    · exact (mem_filter.mp hc).1
    · obtain ⟨D,hd,ed⟩ := mem_biUnion.mp ht
      exact (mem_triangles.mp hd).1.sub ed

theorem small_triangle_count (bh : MixedBound V) {H : Hypergraph V} {m : ℕ} (w : Witness m H)
    {C : Finset V} (hc : Reduction H C) (small : C.card+1=m) :
    (H.delete C).triangles.card + 2 = m := by
  let R := H.delete C
  have sep := small_structure bh w hc small
  have parts := congrArg Finset.card sep.vertex_union
  change R.vertices.card = (R.cubic.vertices ∪ R.triangles.biUnion ground).card at parts
  rw [card_union_of_disjoint (core_disjoint_triangles R),card_biUnion (triangles_apart R
    (H.delete_uniform C w.four)),sum_congr rfl
    (fun D hd => (mem_triangles.mp hd).2.counts.2)] at parts
  have core : R.cubic.vertices.card=16 := (small_core_sizes bh w hc small).1
  simp [core] at parts
  have hv := w.order
  have ord : R.vertices.card+C.card = H.vertices.card := card_sdiff_add_card_eq_card hc.within
  change R.triangles.card + _ = _
  omega

theorem small_core_tau (bh : MixedBound V) {H : Hypergraph V} {m : ℕ} (w : Witness m H)
    {C : Finset V} (hc : Reduction H C) (small : C.card+1=m) :
    (H.delete C).cubic.τ = 6 := by
  let R := H.delete C
  have split := small_structure bh w hc small
  obtain ⟨v,e⟩ := small_core_sizes bh w hc small
  change R.cubic.vertices.card = 16 at v
  change R.cubic.edges.card = 12 at e
  have four : Uniform R.cubic.edges 4 := fun f hf => H.delete_uniform C w.four _ (mem_filter.mp hf).1
  have sub : R.cubic.Subcubic := fun _ hx => (split.cubic_regular hx).le
  have upper := subcubic_four_bound bh four sub
  rw [v,e] at upper
  obtain ⟨x,_⟩ := card_pos.mp (show 0 < R.cubic.vertices.card by omega)
  obtain ⟨T,ht,ct,_⟩ := choices x R.triangles (fun _ h =>
    ⟨(mem_triangles.mp h).1.model,(mem_triangles.mp h).2.counts.1⟩)
  obtain ⟨U,_,hu,cu⟩ := R.cubic.optimal
  have hit : Hits R.edges (U∪T) := by
    rw [split.edge_union]
    intro f hf
    rcases mem_union.mp hf with h|h
    · obtain ⟨z,hz,hzu⟩ := hu f h
      exact ⟨z,hz,mem_union_left _ hzu⟩
    · obtain ⟨z,hz,hzt⟩ := ht f h
      exact ⟨z,hz,mem_union_right _ hzt⟩
  have bd := (R.tau_le hit).trans (card_union_le U T)
  have total := residual_tau bh w hc
  have num := small_triangle_count bh w hc small
  change R.τ+_=_ at total
  change R.triangles.card+_= _ at num
  change R.cubic.τ = 6
  omega

end SparseTuran.Hypergraph
