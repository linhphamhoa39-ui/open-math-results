import SparseTuran.HY.Roots

namespace SparseTuran.HY

open Finset
variable {V : Type*} [DecidableEq V]

/-- Edge criticality forbids a minimum transversal of an embedded graph from
hitting every edge of its nonempty outer boundary. -/
theorem Critical.obstructs_boundary {H B : Hypergraph V} (hc : Critical H)
    (sub : B.edges ⊆ H.edges) (full : B.vertices = support B.edges)
    (hb : (boundary H B.edges).Nonempty) {U : Finset V} (hit : Hits B.edges U)
    (cost : U.card ≤ B.τ) : ¬ Hits (boundary H B.edges) U := by
  intro all
  obtain ⟨g,mg⟩ := hb
  obtain ⟨eg,gb⟩ := mem_sdiff.mp (mem_filter.mp mg).1
  obtain ⟨S,hs,sc⟩ := hc g eg
  have ih : Hits B.edges (S ∩ B.vertices) := by
    intro e he
    have ne : e ≠ g := fun eq => gb (eq ▸ he)
    obtain ⟨x,xe,xs⟩ := hs _ (sub he) ne
    exact ⟨x,xe,mem_inter.mpr ⟨xs,B.contained _ he xe⟩⟩
  have ihSize := B.tau_le ih
  have hh : Hits H.edges ((S \ B.vertices) ∪ U) := by
    intro e he
    by_cases be : e ∈ B.edges
    · obtain ⟨z,ze,zu⟩ := hit _ be
      exact ⟨z,ze,mem_union_right _ zu⟩
    by_cases bd : e ∈ boundary H B.edges
    · obtain ⟨z,ze,zu⟩ := all _ bd
      exact ⟨z,ze,mem_union_right _ zu⟩
    have ne : e ≠ g := fun eq => bd (eq ▸ mg)
    obtain ⟨z,ze,zs⟩ := hs _ he ne
    have nz : z ∉ B.vertices := fun h => bd (mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,be⟩,
      not_disjoint_iff.mpr ⟨z,ze,full ▸ h⟩⟩)
    exact ⟨z,ze,mem_union_left _ (mem_sdiff.mpr ⟨zs,nz⟩)⟩
  have ub := (H.tau_le hh).trans (card_union_le ..)
  have rem := card_sdiff_add_card_inter S B.vertices
  omega

private lemma forced_roots {H B : Hypergraph V} {L : Family V} (hc : Critical H)
    (root : Rooted B L) (sub : B.edges ⊆ H.edges) {e f : Finset V}
    (bd : boundary H B.edges = {e,f}) {x y : V} (xe : x ∈ e) (xv : x ∈ B.vertices)
    (yf : y ∈ f) (yv : y ∈ B.vertices) : {x,y} ∈ L := by
  by_contra no
  obtain ⟨T,ht,tc,inT⟩ := root.fits_pair x xv y yv no
  apply hc.obstructs_boundary sub root.bad.full_support (by simp [bd]) ht tc
  intro g hg
  rw [bd] at hg
  simp only [mem_insert,mem_singleton] at hg
  rcases hg with rfl|rfl
  · exact ⟨x,xe,inT (by simp)⟩
  · exact ⟨y,yf,inT (by simp)⟩

lemma Rooted.unique_partner {H : Hypergraph V} {L : Family V} (root : Rooted H L) {x y z : V}
    (a : {x,y} ∈ L) (b : {z,y} ∈ L) : x = z := by
  have same : ({x,y} : Finset V) = {z,y} := by
    by_contra ne
    exact disjoint_left.mp (root.apart _ a _ b ne) (by simp : y ∈ ({x,y} : Finset V)) (by simp)
  have xy : x ≠ y := by
    intro eq
    have sz := (root.pair _ a).1
    simp [eq] at sz
  have hit : x ∈ ({z,y} : Finset V) := same ▸ mem_insert_self ..
  simpa [xy] using hit

/-- The two outer edges of a bad block in an edge-critical graph each meet it
at one point. These points form one of its marked atomic pairs. -/
theorem Critical.two_boundary_ports {H B : Hypergraph V} {L : Family V} (crit : Critical H)
    (root : Rooted B L) (sub : B.edges ⊆ H.edges) {e f : Finset V}
    (bd : boundary H B.edges = {e,f}) :
    ∃ a b : V, a ≠ b ∧ {a,b} ∈ L ∧ e ∩ B.vertices = {a} ∧ f ∩ B.vertices = {b} := by
  have me : e ∈ boundary H B.edges := by simp [bd]
  have mf : f ∈ boundary H B.edges := by simp [bd]
  obtain ⟨a,ae,av'⟩ := not_disjoint_iff.mp (mem_filter.mp me).2
  obtain ⟨b,bf,bv'⟩ := not_disjoint_iff.mp (mem_filter.mp mf).2
  have av : a ∈ B.vertices := root.bad.full_support ▸ av'
  have bv : b ∈ B.vertices := root.bad.full_support ▸ bv'
  have pair := forced_roots crit root sub bd ae av bf bv
  have distinct : a ≠ b := by intro eq; have c := (root.pair _ pair).1; simp [eq] at c
  refine ⟨a,b,distinct,pair,?_,?_⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨ze,zv⟩ := mem_inter.mp hz
      exact mem_singleton.mpr (root.unique_partner (forced_roots crit root sub bd ze zv bf bv) pair)
    · intro hz
      exact (mem_singleton.mp hz) ▸ mem_inter.mpr ⟨ae,av⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨zf,zv⟩ := mem_inter.mp hz
      have pair' : {z,a} ∈ L := by simpa [pair_comm z a] using forced_roots crit root sub bd ae av zf zv
      have pair'' : {b,a} ∈ L := by simpa [pair_comm b a] using pair
      exact mem_singleton.mpr (root.unique_partner pair' pair'')
    · intro hz
      exact (mem_singleton.mp hz) ▸ mem_inter.mpr ⟨bf,bv⟩

end SparseTuran.HY
