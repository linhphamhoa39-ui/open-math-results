import SparseTuran.LargeStructure.Ninth

namespace SparseTuran.LargeStructure

open Finset Matching

variable {V : Type*} [DecidableEq V]

/-- Order of the nine labels used by the core-transversal computation. -/
def coreFamily (f : Fin 9 → V) : Family V :=
  {{f 0,f 2,f 3,f 4}, {f 5,f 6,f 7,f 8}, {f 1,f 0,f 5,f 6},
    {f 1,f 0,f 7,f 8}, {f 1,f 2,f 3,f 4}}

structure Decomposition (R : Hypergraph V) (m : ℕ) where
  label : Fin 9 ↪ V
  triangles : Finset (Family V)
  number : triangles.card + 1 = m
  models : ∀ T ∈ triangles, CMModel T ∧ T.card = 3
  components : triangles.toSet.PairwiseDisjoint ground
  disjoint : Disjoint (univ.image label) (triangles.biUnion ground)
  edges : R.edges = coreFamily label ∪ triangles.biUnion id
  vertices : R.vertices = univ.image label ∪ triangles.biUnion ground

private def swap {G : Hypergraph V} {m : ℕ} (d : AfterDeletion G m) : AfterDeletion G m where
  X := d.Y
  Y := d.X
  triangles := d.triangles
  xsize := d.ysize
  ysize := d.xsize
  disjoint := d.disjoint.symm
  apart := by rw [union_comm]; exact d.apart
  models := d.models
  components := d.components
  number := d.number
  edges := by rw [pair_comm]; exact d.edges
  vertices := by rw [union_comm d.Y d.X]; exact d.vertices

private theorem labels (p : V) {X Y : Finset V} {F : Family V} (s : CoreShape X Y F) :
    ∃ f : Fin 9 → V, f 1 = p ∧
      univ.image f = insert p (X ∪ Y) ∧
      ({X,Y} ∪ F.image (insert p)) = coreFamily f := by
  obtain ⟨w,tailSet,armA,armB,ts,asize,bsize,_,_,first,second,rowFamily⟩ := s
  obtain ⟨x,y,z,_,_,_,tail⟩ := card_eq_three.mp ts
  obtain ⟨a,b,_,A⟩ := card_eq_two.mp asize
  obtain ⟨c,d,_,B⟩ := card_eq_two.mp bsize
  let f : Fin 9 → V := ![w,p,x,y,z,a,b,c,d]
  refine ⟨f,rfl,?_,?_⟩
  · have nine : (univ : Finset (Fin 9)) = {0,1,2,3,4,5,6,7,8} := by decide
    rw [nine,first,second,tail,A,B]
    ext v
    simp [f]
    tauto
  · have four : ({a,b} ∪ {c,d} : Finset V) = {a,b,c,d} := by ext v; simp; tauto
    rw [first,second,rowFamily,tail,A,B,four]
    ext e
    simp [f,coreFamily]
    tauto

private theorem package (R : Hypergraph V) (p : V) (hp : p ∈ R.vertices) {m : ℕ}
    (d : AfterDeletion (R.delete {p}) m) (s : CoreShape d.X d.Y (rows R p)) :
    ∃ k : Decomposition R m, k.label 1 = p := by
  obtain ⟨f,anchor,range,edges⟩ := labels p s
  have pg : p ∉ (R.delete {p}).vertices := fun h => (mem_sdiff.mp h).2 (mem_singleton_self p)
  have outside : p ∉ d.X∪d.Y := fun h => pg (d.vertices.symm ▸ mem_union_left _ h)
  have nt : p ∉ d.triangles.biUnion ground := fun h => pg (d.vertices.symm ▸ mem_union_right _ h)
  have inject : Function.Injective f := by
    have sz : (univ.image f).card = (univ : Finset (Fin 9)).card := by
      rw [range,card_insert_of_not_mem outside,card_union_of_disjoint d.disjoint,d.xsize,d.ysize]
      decide
    have h := injOn_of_card_image_eq sz
    exact fun i j => h (mem_univ i) (mem_univ j)
  let lab : Fin 9 ↪ V := ⟨f,inject⟩
  refine ⟨⟨lab,d.triangles,d.number,d.models,d.components,?_,?_,?_⟩,anchor⟩
  · change Disjoint (univ.image f) _
    rw [range,disjoint_insert_left]
    exact ⟨nt,d.apart⟩
  · change R.edges = coreFamily f ∪ _
    rw [restore_edges R p,d.edges,← edges]
    ac_rfl
  · change R.vertices = univ.image f ∪ _
    rw [range,insert_union]
    have vr : R.vertices = insert p (R.delete {p}).vertices := by
      change R.vertices = insert p (R.vertices \ {p})
      rw [sdiff_singleton_eq_erase,insert_erase hp]
    rw [vr,d.vertices]

/-- From the actual residual hypergraph in the large-packing case, recover
the five labelled core edges and all separated doubled triangles. The chosen
cubic point is label one. -/
theorem structure_at (R : Hypergraph V) (m : ℕ) (u : Uniform R.edges 4)
    (nv : R.vertices.card = 6*m+3) (ne : R.edges.card = 3*m+2)
    (hard : 2*m+1 ≤ R.τ) (mindeg : ∀ v ∈ R.vertices, 2 ≤ R.degree v)
    (p : V) (hp : p ∈ R.vertices) (degree : R.degree p = 3) :
    ∃ k : Decomposition R m, k.label 1 = p := by
  obtain ⟨d⟩ := deletion_partition R m u nv ne hard p hp degree
  have outside (z : V) (hz : z ∈ (rows R p).biUnion id) (hn : z ∉ d.X ∪ d.Y) :
      z ∈ d.triangles.biUnion ground := by
    obtain ⟨e,he,hv⟩ := mem_biUnion.mp hz
    have vg := (row_properties R p u e he).2.1 hv
    rw [d.vertices] at vg
    exact (mem_union.mp vg).resolve_left hn
  have bad₁ (x : V) (hx : x ∈ d.X) (y : V) (hy : y ∈ d.Y)
      (hit : ∀ e ∈ rows R p, x ∈ e ∨ y ∈ e) : False := by
    apply row_obstruction R p d hard x y x hx hy
    intro e he
    exact (hit e he).imp_right Or.inl
  have bad₂ (z : V) (hz : z ∈ (rows R p).biUnion id) (hn : z ∉ d.X∪d.Y)
      (x : V) (hx : x ∈ d.X) (y : V) (hy : y ∈ d.Y)
      (hit : ∀ e ∈ rows R p, x ∈ e ∨ y ∈ e ∨ z ∈ e) : False := by
    apply row_obstruction R p d hard x y z hx hy
    intro e he
    exact (hit e he).imp_right (fun h => h.imp_right fun h => ⟨h,outside z hz hn⟩)
  rcases classify_ninth d.xsize d.ysize d.disjoint ((rows_size R p).trans degree)
      (fun t ht => (row_properties R p u t ht).1) (rows_cover_pair R p d mindeg)
      bad₁ bad₂ with h|h
  · obtain ⟨s⟩ := h
    exact package R p hp d s
  · obtain ⟨s⟩ := h
    exact package R p hp (swap d) s

end SparseTuran.LargeStructure
