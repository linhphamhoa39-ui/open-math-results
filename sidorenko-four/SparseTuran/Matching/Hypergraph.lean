import SparseTuran.Matching.CM
import SparseTuran.Hypergraph

namespace SparseTuran.Matching

open Finset

variable {V : Type*} [DecidableEq V]

/-- Chvátal–McDiarmid in the common hypergraph/transversal-number interface. -/
theorem cm (H : Hypergraph V) (u : Uniform H.edges 4) :
    6*H.τ ≤ H.vertices.card + 2*H.edges.card := by
  obtain ⟨T,_,ht,budget⟩ := cm_cover H.vertices H.edges u H.contained
  have h := H.tau_le ht
  omega

theorem cm_equal_degree (H : Hypergraph V) (u : Uniform H.edges 4)
    (equal : 6*H.τ = H.vertices.card + 2*H.edges.card) (q : V) (hq : q ∈ H.vertices) :
    H.degree q ≤ 2 := by
  by_contra! higher
  obtain ⟨T,_,ht,less⟩ := strict_of_high H.vertices H.edges u H.contained q hq higher
  have h := H.tau_le ht
  omega

/-- At equality every maximum matching of the dual incidence pairs attains
the exact charge bound. -/
theorem cm_equal_links (H : Hypergraph V) (u : Uniform H.edges 4)
    (equal : 6*H.τ = H.vertices.card + 2*H.edges.card) {M : Finset V}
    (maximum : Maximum (doublePoints H.vertices H.edges) (incident H.edges) M) :
    (doublePoints H.vertices H.edges).card = 6*M.card := by
  have lb := link_bound maximum (fun a ha => (mem_filter.mp ha).2) (dual_degree _ _ u)
  obtain ⟨T,_,ht,card⟩ := cover_of_matching _ _ u H.contained maximum
  have htau := H.tau_le ht
  have deg := twice_enough _ _ u H.contained (cm_equal_degree H u equal)
  omega

end SparseTuran.Matching
