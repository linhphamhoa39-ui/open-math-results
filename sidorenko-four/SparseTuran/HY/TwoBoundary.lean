import SparseTuran.HY.ContractionBlocks

namespace SparseTuran.HY

open Finset
variable {V : Type*} [DecidableEq V]

/-- Subclaim 3(a), in the attachment form used for contraction. -/
theorem Critical.pair_attachment {H B : Hypergraph V} (crit : Critical H)
    (bad : Bad B) (sub : B.edges ⊆ H.edges) (tw : (boundary H B.edges).card = 2) :
    ∃ a, PairAttachment H B a := by
  obtain ⟨e,f,_,eq⟩ := card_eq_two.mp tw
  obtain ⟨L,root⟩ := bad.rooted
  obtain ⟨s,t,ne,mark,es,ft⟩ := crit.two_boundary_ports root sub eq
  let a : Finset V := {s,t}
  have both := (root.pair _ mark).2
  have shape (d : Finset V) (hm : d ∈ H.edges \ B.edges) :
      d ∩ B.vertices = ∅ ∨ d ∩ B.vertices = {s} ∨ d ∩ B.vertices = {t} := by
    by_cases dis : Disjoint d B.vertices
    · exact Or.inl (disjoint_iff_inter_eq_empty.mp dis)
    · have m : d ∈ boundary H B.edges := mem_filter.mpr ⟨hm,bad.full_support ▸ dis⟩
      rw [eq] at m
      rcases mem_insert.mp m with h|h
      · exact Or.inr (Or.inl (h ▸ es))
      · exact Or.inr (Or.inr ((mem_singleton.mp h) ▸ ft))
  refine ⟨a,⟨⟨L,root,mark⟩,sub,?_,?_⟩⟩
  · intro d hm
    rcases shape d hm with eq|eq|eq <;> simp [a,eq]
  · intro mem
    have full : a ∩ B.vertices = a := inter_eq_left.mpr both
    have sz : a.card = 2 := (root.pair _ mark).1
    rcases shape a mem with trivial|trivial|trivial <;> rw [full] at trivial <;> simp [trivial] at sz

/-- A contracted block in a minimal failure has only its two attaching points. -/
theorem PairAttachment.two_points {H B : Hypergraph V} {a : Finset V}
    (h : PairAttachment H B a) (m : MinimalFailure H) : B.vertices.card = 2 := by
  have atLeast := card_le_card h.pair.2
  have sz := h.pair.1
  by_contra ne
  have edges : B.edges.Nonempty := by
    obtain ⟨s,sp⟩ := h.bad.vertices_nonempty
    obtain ⟨g,gm,_⟩ := h.bad.on_edge s sp
    exact ⟨g,gm⟩
  have small : size h.contract < size H := by
    have ve := h.points_count
    have ed := h.edges_count
    have pos := card_pos.mpr edges
    unfold size
    omega
  have lo := m.fails
  have up := m.smaller _ (h.admissible m.admissible) small
  unfold Bound at lo up
  rw [h.uncorrected m] at up
  simp only [phi,m.b0_zero,m.b1_zero,Nat.mul_zero,Nat.add_zero] at lo
  have w := h.weights
  have exactB := h.bad.exact
  have tau := h.tau_lift
  omega

/-- Subclaim 3(b). A bad subgraph with just two outside edges must be an atom. -/
theorem MinimalFailure.atom_of_two_boundary {H B : Hypergraph V} (m : MinimalFailure H)
    (bad : Bad B) (sub : B.edges ⊆ H.edges) (two : (boundary H B.edges).card = 2) :
    Atom B := by
  obtain ⟨a,h⟩ := m.critical.pair_attachment bad sub two
  have sz := h.two_points m
  have all (e : Finset V) (he : e ∈ B.edges) : e = B.vertices := by
    apply eq_of_subset_of_card_le (B.contained _ he)
    rw [sz]
    exact (m.admissible.edge_size _ (sub he)).1
  obtain ⟨u,bu⟩ := bad.vertices_nonempty
  obtain ⟨f,hf,_⟩ := bad.on_edge u bu
  refine ⟨B.vertices,sz,rfl,?_⟩
  apply Subset.antisymm (fun e he => mem_singleton.mpr (all e he)) (singleton_subset_iff.mpr ?_)
  exact all f hf ▸ hf

end SparseTuran.HY
