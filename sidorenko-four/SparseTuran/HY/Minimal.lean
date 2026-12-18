import SparseTuran.HY.PackingWeight
import SparseTuran.Operations

namespace SparseTuran.HY

open Finset
variable {V : Type*} [DecidableEq V]

/-- The domain of Henning–Yeo's mixed-edge transversal inequality. -/
structure Admissible (H : Hypergraph V) : Prop where
  edge_size : ∀ e ∈ H.edges, 2 ≤ e.card ∧ e.card ≤ 4
  degree : ∀ x ∈ H.vertices, H.degree x ≤ 3

noncomputable def Bound (H : Hypergraph V) : Prop := 24 * H.τ ≤ phi H

def size (H : Hypergraph V) := H.vertices.card + H.edges.card

/-- All inequalities for smaller admissible hypergraphs are available in the
structural contradiction argument. -/
structure MinimalFailure (H : Hypergraph V) : Prop where
  admissible : Admissible H
  fails : ¬ Bound H
  smaller : ∀ K : Hypergraph V, Admissible K → size K < size H → Bound K

/-- It suffices to rule out minimal counterexamples on the given ambient type. -/
theorem bound_of_no_minimal (no : ∀ H : Hypergraph V, ¬ MinimalFailure H)
    {H : Hypergraph V} (ha : Admissible H) : Bound H := by
  classical
  by_contra bad
  let P (n : ℕ) := ∃ G : Hypergraph V, size G = n ∧ Admissible G ∧ ¬ Bound G
  have witness : ∃ n, P n := ⟨size H,H,rfl,ha,bad⟩
  obtain ⟨G,hs,hG,hb⟩ := Nat.find_spec witness
  apply no G ⟨hG,hb,?_⟩
  intro K hK hk
  by_contra fail
  have lb := Nat.find_min' witness (show P (size K) from ⟨K,rfl,hK,fail⟩)
  omega

/-- A candidate reduction cannot pay for enough newly selected vertices. -/
theorem MinimalFailure.insufficient {H K : Hypergraph V} (h : MinimalFailure H)
    (ok : Admissible K) (small : size K < size H) {a : ℕ} (lift : H.τ ≤ K.τ + a) :
    phi H < phi K + 24*a := by
  have lo := h.fails
  have up := h.smaller K ok small
  unfold Bound at lo up
  omega

/-- Edge deletion keeps unused points in the carrier. -/
def discard (H : Hypergraph V) (e : Finset V) : Hypergraph V where
  vertices := H.vertices
  edges := H.edges.erase e
  contained := fun g hg => H.contained g (mem_of_mem_erase hg)
  nonempty := fun g hg => H.nonempty g (mem_of_mem_erase hg)

lemma discard_admissible {H : Hypergraph V} (h : Admissible H) (e : Finset V) :
    Admissible (discard H e) := by
  refine ⟨fun g hg => h.edge_size g (mem_of_mem_erase hg),?_⟩
  intro x hx
  apply le_trans _ (h.degree x hx)
  exact card_le_card (filter_subset_filter _ (erase_subset ..))

/-- Every edge of a minimal failure is transversal-critical. The proof applies
whether or not the deleted edge contains another edge. -/
theorem MinimalFailure.critical {H : Hypergraph V} (h : MinimalFailure H) : Critical H := by
  intro e he
  let K := discard H e
  have dec := card_erase_add_one he
  have small : size K < size H := by change H.vertices.card + (H.edges.erase e).card < _; unfold size; omega
  have good : Bound K := h.smaller K (discard_admissible h.admissible e) small
  have bad := h.fails
  have lower : phi K ≤ phi H := phi_delete_edge he rfl rfl (h.admissible.edge_size e he)
  unfold Bound at good bad
  obtain ⟨T,_,ht,tc⟩ := K.optimal
  exact ⟨T,fun d hd ne => ht d (mem_erase.mpr ⟨ne,hd⟩),by omega⟩

/-- Claim 2(c) follows because any unique external edge at a bad block would
contradict edge criticality. -/
theorem MinimalFailure.no_one_blocks {H : Hypergraph V} (h : MinimalFailure H) :
    blocks H 1 = ∅ := by
  apply eq_empty_of_forall_not_mem
  intro F hf
  obtain ⟨sub,⟨B,hb,eq,_⟩,hc⟩ := mem_blocks.mp hf
  apply no_one_boundary_in_critical h.critical hb (eq ▸ sub)
  simpa [eq] using hc

theorem MinimalFailure.b1_zero {H : Hypergraph V} (h : MinimalFailure H) : b1 H = 0 := by
  apply Nat.le_zero.mp
  apply Finset.sup_le
  intro M hM
  have sub := (mem_packings.mp hM).1
  rw [h.no_one_blocks] at sub
  simp [subset_empty.mp sub]

/-- Claim 1. A minimal counterexample has no two edges with one properly
contained in the other. The potential inequality here includes newly exposed
bad blocks. -/
theorem MinimalFailure.no_contained_edges {H : Hypergraph V} (h : MinimalFailure H)
    {e f : Finset V} (he : e ∈ H.edges) (hf : f ∈ H.edges) (sub : e ⊆ f) : e = f := by
  by_contra ne
  let K := discard H f
  have heK : e ∈ K.edges := mem_erase.mpr ⟨ne,he⟩
  obtain ⟨T,_,hT,ht⟩ := K.optimal
  have lift : H.τ ≤ K.τ := by
    rw [← ht]
    apply H.tau_le
    intro g hg
    by_cases eq : g = f
    · obtain ⟨x,xe,xt⟩ := hT e heK
      exact ⟨x,eq ▸ sub xe,xt⟩
    · exact hT g (mem_erase.mpr ⟨eq,hg⟩)
  have dec := card_erase_add_one hf
  have small : size K < size H := by change H.vertices.card + (H.edges.erase f).card < _; unfold size; omega
  have low := h.insufficient (discard_admissible h.admissible f) small (a:=0) (by simpa using lift)
  change phi H < phi K + 24*0 at low
  have up : phi K ≤ phi H := phi_delete_edge hf rfl rfl (h.admissible.edge_size f hf)
  omega

end SparseTuran.HY
