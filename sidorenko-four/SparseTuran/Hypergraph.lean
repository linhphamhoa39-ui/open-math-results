import SparseTuran.Transversal

namespace SparseTuran

variable {V : Type*} [DecidableEq V]

/-- An explicit carrier keeps track of vertices made isolated by deletions. -/
structure Hypergraph (V : Type*) where
  vertices : Finset V
  edges : Family V
  contained : ∀ e ∈ edges, e ⊆ vertices
  nonempty : ∀ e ∈ edges, e.Nonempty

namespace Hypergraph

omit [DecidableEq V] in
theorem hits_vertices (H : Hypergraph V) : Hits H.edges H.vertices := by
  intro e he
  obtain ⟨x,hx⟩ := H.nonempty e he
  exact ⟨x,hx,H.contained e he hx⟩

noncomputable def τ (H : Hypergraph V) : ℕ :=
  sInf {k : ℕ | ∃ T ⊆ H.vertices, Hits H.edges T ∧ T.card = k}

omit [DecidableEq V] in
theorem optimal (H : Hypergraph V) : ∃ T ⊆ H.vertices, Hits H.edges T ∧ T.card = H.τ := by
  exact Nat.sInf_mem (s:={k : ℕ | ∃ T ⊆ H.vertices, Hits H.edges T ∧ T.card = k})
    ⟨_,H.vertices,Finset.Subset.refl _,H.hits_vertices,rfl⟩

theorem tau_le (H : Hypergraph V) {T : Finset V} (h : Hits H.edges T) : H.τ ≤ T.card := by
  have h' : Hits H.edges (T ∩ H.vertices) := by
    intro e he
    obtain ⟨x,hx,ht⟩ := h e he
    exact ⟨x,hx,Finset.mem_inter.mpr ⟨ht,H.contained e he hx⟩⟩
  exact (Nat.sInf_le (s:={k : ℕ | ∃ S ⊆ H.vertices, Hits H.edges S ∧ S.card = k})
    ⟨T ∩ H.vertices,Finset.inter_subset_right,h',rfl⟩).trans
    (Finset.card_le_card Finset.inter_subset_left)

def pencil (H : Hypergraph V) (x : V) := H.edges.filter (x ∈ ·)
def degree (H : Hypergraph V) (x : V) := (H.pencil x).card

/-- Select each vertex of S and discard all edges already hit. -/
def delete (H : Hypergraph V) (S : Finset V) : Hypergraph V where
  vertices := H.vertices \ S
  edges := H.edges.filter fun e => Disjoint e S
  contained := by
    intro e he x hx
    obtain ⟨he,hd⟩ := Finset.mem_filter.mp he
    exact Finset.mem_sdiff.mpr ⟨H.contained e he hx,Finset.disjoint_left.mp hd hx⟩
  nonempty := fun e h => H.nonempty e (Finset.mem_filter.mp h).1

theorem lift_delete (H : Hypergraph V) (S : Finset V) {T : Finset V}
    (h : Hits (H.delete S).edges T) : Hits H.edges (S ∪ T) := by
  intro e he
  by_cases hd : Disjoint e S
  · obtain ⟨x,hx,ht⟩ := h e (Finset.mem_filter.mpr ⟨he,hd⟩)
    exact ⟨x,hx,Finset.mem_union_right _ ht⟩
  · obtain ⟨x,hx,hs⟩ := Finset.not_disjoint_iff.mp hd
    exact ⟨x,hx,Finset.mem_union_left _ hs⟩

theorem tau_delete (H : Hypergraph V) (S : Finset V) : H.τ ≤ S.card + (H.delete S).τ := by
  obtain ⟨T,_,hT,ht⟩ := (H.delete S).optimal
  exact (H.tau_le (H.lift_delete S hT)).trans ((Finset.card_union_le S T).trans (by rw [ht]))

theorem delete_uniform (H : Hypergraph V) (S : Finset V) {k : ℕ} (h : Uniform H.edges k) :
    Uniform (H.delete S).edges k := fun e he => h e (Finset.mem_filter.mp he).1

theorem singleton_size (H : Hypergraph V) (x : V) :
    (H.delete {x}).edges.card + H.degree x = H.edges.card := by
  show (H.edges.filter (fun e => Disjoint e {x})).card + (H.edges.filter (x ∈ ·)).card = _
  simpa [Finset.disjoint_singleton_right, Nat.add_comm] using
    (Finset.filter_card_add_filter_neg_card_eq_card (s:=H.edges) (fun e => x ∈ e))

theorem degree_sum (H : Hypergraph V) :
    ∑ x ∈ H.vertices, H.degree x = ∑ e ∈ H.edges, e.card := by
  classical
  simp_rw [degree,pencil,Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [← Finset.card_filter]
  have eq : H.vertices.filter (· ∈ e) = e := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨H.contained e he h,h⟩⟩
  rw [eq]

@[simp] theorem delete_empty (H : Hypergraph V) : H.delete ∅ = H := by
  cases H
  simp [delete]

theorem delete_union (H : Hypergraph V) (S T : Finset V) :
    (H.delete S).delete T = H.delete (S ∪ T) := by
  cases H with
  | mk A E hc hn =>
    unfold delete
    congr 1
    · ext x
      simp
      tauto
    · ext e
      simp [Finset.disjoint_union_right]
      tauto

theorem singleton_order {H : Hypergraph V} {x : V} (hx : x ∈ H.vertices) :
    (H.delete {x}).vertices.card + 1 = H.vertices.card := by
  change (H.vertices \ {x}).card + 1 = _
  rw [Finset.sdiff_singleton_eq_erase,Finset.card_erase_add_one hx]

end Hypergraph
end SparseTuran
