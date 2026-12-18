import SparseTuran.Reduction.Residual

namespace SparseTuran.Hypergraph
open Finset
variable {V : Type*} [DecidableEq V]

/-- A counterexample on an arbitrary label type, with no smaller parameter
giving a counterexample on the same label type. Deletions preserve the type. -/
structure Minimal (m : ℕ) (H : Hypergraph V) : Prop extends Witness m H where
  smaller : ∀ k < m, ∀ J : Hypergraph V, ¬ Witness k J

omit [DecidableEq V] in
theorem minimal_of_witness {m : ℕ} {H : Hypergraph V} (w : Witness m H) :
    ∃ k ≤ m, ∃ J : Hypergraph V, Minimal k J := by
  classical
  let P := fun k => ∃ J : Hypergraph V, Witness k J
  have some : ∃ k, P k := ⟨m,H,w⟩
  let k := Nat.find some
  obtain ⟨J,hJ⟩ := Nat.find_spec some
  refine ⟨k,Nat.find_min' some ⟨H,w⟩,J,hJ,?_⟩
  intro j hj G hg
  exact (Nat.find_min some hj) ⟨G,hg⟩

theorem target_of_no_minimal (m : ℕ) (hm : 0 < m)
    (none : ∀ k, ∀ J : Hypergraph (Fin (7*m+3)), ¬ Minimal k J) : TransversalTarget m := by
  intro E u es
  let H : Hypergraph (Fin (7*m+3)) := ⟨univ,E,fun _ _ => subset_univ _,
    fun e he => card_pos.mp (by rw [u e he]; decide)⟩
  obtain ⟨T,_,ht,tc⟩ := H.optimal
  refine ⟨T,?_,ht⟩
  by_contra! larger
  have hard : 3*m+1 ≤ H.τ := by omega
  have w : Witness m H := ⟨hm,u,by simp [H],es,hard⟩
  obtain ⟨k,_,J,h⟩ := minimal_of_witness w
  exact none k J h

/-- Removing a separated seven-vertex, seven-edge part coverable by three
points contradicts minimality, including at the initial parameter. -/
theorem Minimal.no_seven {m : ℕ} {H : Hypergraph V} (w : Minimal m H)
    (S : Finset V) (within : S ⊆ H.vertices) (seven : S.card = 7)
    (size : (H.delete S).edges.card + 7 = H.edges.card)
    (lift : H.τ ≤ 3 + (H.delete S).τ) : False := by
  let J := H.delete S
  have ord : J.vertices.card+S.card = H.vertices.card := card_sdiff_add_card_eq_card within
  have u := H.delete_uniform S w.four
  have hv := w.order
  have he := w.size
  have hard := w.hard
  have positive := w.positive
  change J.edges.card+7 = _ at size
  change H.τ ≤ 3+J.τ at lift
  by_cases base : m = 1
  · obtain ⟨e,he⟩ := card_pos.mp (show 0 < J.edges.card by omega)
    have small := card_le_card (J.contained e he)
    have four := u e he
    omega
  · exact w.smaller (m-1) (by omega) J ⟨by omega,u,by omega,by omega,by omega⟩

theorem tau_partition {H : Hypergraph V} (S : Finset V) (D : Family V)
    (edges : H.edges = D ∪ (H.delete S).edges) {T : Finset V} (ht : Hits D T) :
    H.τ ≤ T.card + (H.delete S).τ := by
  obtain ⟨U,_,hu,uc⟩ := (H.delete S).optimal
  have hits : Hits H.edges (T ∪ U) := by
    rw [edges]
    intro e he
    rcases mem_union.mp he with hd|hr
    · obtain ⟨x,hx,xt⟩ := ht e hd
      exact ⟨x,hx,mem_union_left _ xt⟩
    · obtain ⟨x,hx,xu⟩ := hu e hr
      exact ⟨x,hx,mem_union_right _ xu⟩
  exact (H.tau_le hits).trans ((card_union_le T U).trans (by rw [uc]))

end SparseTuran.Hypergraph
