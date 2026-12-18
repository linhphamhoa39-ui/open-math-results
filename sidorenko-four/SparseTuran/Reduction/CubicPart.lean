import SparseTuran.Reduction.Model
import SparseTuran.Reduction.Rows

namespace SparseTuran.Hypergraph
open Finset Matching HY LargeStructure
variable {V : Type*} [DecidableEq V]

/-- The subgraph induced on degree-three vertices. -/
def cubic (R : Hypergraph V) : Hypergraph V where
  vertices := R.vertices.filter (R.degree · = 3)
  edges := R.edges.filter fun e => ∀ y ∈ e, R.degree y = 3
  contained := by
    intro e he x hx
    obtain ⟨he,all⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨R.contained _ he hx,all x hx⟩
  nonempty := fun e he => R.nonempty _ (mem_filter.mp he).1

/-- A degree-two vertex can carry its incident edge only inside the unique
triangle returned by the equality analysis. -/
structure CubicOrTriangle (R : Hypergraph V) : Prop where
  degrees : ∀ x ∈ R.vertices, R.degree x = 2 ∨ R.degree x = 3
  double : ∀ x ∈ R.vertices, R.degree x = 2 →
    ∃ D : Family V, IsolatedModel R D ∧ Triangle D ∧ x ∈ ground D

theorem small_structure (bh : MixedBound V) {H : Hypergraph V} {m : ℕ} (w : Witness m H)
    {C : Finset V} (hc : Reduction H C) (small : C.card+1=m) : CubicOrTriangle (H.delete C) := by
  let R := H.delete C
  have ord : R.vertices.card+C.card = H.vertices.card := card_sdiff_add_card_eq_card hc.within
  have he := (reduction_tight bh w hc).size
  have ht := residual_tau bh w hc
  change R.edges.card+_= _ at he
  change R.τ+_=_ at ht
  have eq : 12*R.τ=3*R.vertices.card+2*R.edges.card := by have := w.order; have := w.size; omega
  exact ⟨residual_degrees bh w hc,fun _ hx hd =>
    triangle_at_equality bh (H.delete_uniform C w.four) hc.subcubic eq hx hd⟩

theorem _root_.SparseTuran.Matching.IsolatedModel.mem_of_touch {R : Hypergraph V} {D : Family V}
    (iso : IsolatedModel R D) {e : Finset V} (he : e ∈ R.edges) {x : V}
    (hx : x ∈ e) (xd : x ∈ ground D) : e ∈ D := by
  by_contra out
  exact disjoint_left.mp (iso.separated e he out) hx xd

theorem degree_on_triangle {R : Hypergraph V} {D : Family V}
    (iso : IsolatedModel R D) (tri : Triangle D) {x : V} (hx : x ∈ ground D) :
    R.degree x = 2 := by rw [degree,iso.pencil_eq hx,tri.incidence hx]

theorem CubicOrTriangle.same_degree {R : Hypergraph V} (h : CubicOrTriangle R)
    {e : Finset V} (he : e ∈ R.edges) {x y : V} (hx : x ∈ e) (hy : y ∈ e) :
    R.degree x = R.degree y := by
  have one (u v : V) (eu : u ∈ e) (ev : v ∈ e) (hu : R.degree u = 2) : R.degree v = 2 := by
    obtain ⟨D,iso,tri,ud⟩ := h.double u (R.contained e he eu) hu
    have hd := Matching.IsolatedModel.mem_of_touch iso he eu ud
    exact degree_on_triangle iso tri (mem_biUnion.mpr ⟨e,hd,ev⟩)
  rcases h.degrees x (R.contained e he hx) with dx|dx
  · exact dx.trans (one x y hx hy dx).symm
  rcases h.degrees y (R.contained e he hy) with dy|dy
  · exact (one y x hy hx dy).trans dy.symm
  · exact dx.trans dy.symm

theorem CubicOrTriangle.cubic_pencil {R : Hypergraph V} (h : CubicOrTriangle R) {x : V}
    (hx : x ∈ (cubic R).vertices) : (cubic R).pencil x = R.pencil x := by
  ext e
  constructor
  · intro hf
    obtain ⟨he,hxe⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨(mem_filter.mp he).1,hxe⟩
  · intro hf
    obtain ⟨he,hxe⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨he,fun y hy => (h.same_degree he hy hxe).trans
      (mem_filter.mp hx).2⟩,hxe⟩

theorem CubicOrTriangle.cubic_regular {R : Hypergraph V} (h : CubicOrTriangle R) {x : V}
    (hx : x ∈ R.cubic.vertices) : R.cubic.degree x = 3 := by
  rw [degree,h.cubic_pencil hx]
  exact (mem_filter.mp hx).2

theorem small_core_sizes (bh : MixedBound V) {H : Hypergraph V} {m : ℕ} (w : Witness m H)
    {C : Finset V} (hc : Reduction H C) (small : C.card+1=m) :
    (H.delete C).cubic.vertices.card = 16 ∧ (H.delete C).cubic.edges.card = 12 := by
  let R := H.delete C
  have cnt := residual_cubic_count bh w hc
  change R.cubic.vertices.card + _ = _ at cnt
  have size : R.cubic.vertices.card=16 := by omega
  have regular (x) (hx : x ∈ R.cubic.vertices) : R.cubic.degree x = 3 :=
    (small_structure bh w hc small).cubic_regular hx
  have deg := R.cubic.degree_sum
  have u : Uniform R.cubic.edges 4 := fun e he => H.delete_uniform C w.four e (mem_filter.mp he).1
  rw [sum_congr rfl regular,sum_congr rfl u] at deg
  simp [size] at deg
  exact ⟨size,by change R.cubic.edges.card=12; omega⟩

end SparseTuran.Hypergraph
