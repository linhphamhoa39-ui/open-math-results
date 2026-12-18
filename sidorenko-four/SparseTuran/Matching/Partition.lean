import SparseTuran.Matching.Equality

namespace SparseTuran.Matching

open Finset

variable {V : Type*} [DecidableEq V]

def ground (D : Family V) := D.biUnion id

theorem model_nonempty {D : Family V} (h : CMModel D) : D.Nonempty := by
  cases h <;> simp

theorem ground_subset {H : Hypergraph V} {D : Family V} (sub : D ⊆ H.edges) :
    ground D ⊆ H.vertices := by
  intro x hx
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
  exact H.contained e (sub he) hx

theorem edges_after_peel {H : Hypergraph V} {D : Family V} (p : IsolatedModel H D) :
    (H.delete (ground D)).edges = H.edges \ D := by
  ext e
  change e ∈ H.edges.filter (fun f => Disjoint f (ground D)) ↔ _
  constructor
  · intro h
    have ⟨he,hd⟩ := mem_filter.mp h
    apply mem_sdiff.mpr
    refine ⟨he,?_⟩
    intro hD
    obtain ⟨v,hv⟩ := H.nonempty e he
    exact disjoint_left.mp hd hv (mem_biUnion.mpr ⟨e,hD,hv⟩)
  · intro h
    obtain ⟨he,hn⟩ := mem_sdiff.mp h
    exact mem_filter.mpr ⟨he,p.separated e he hn⟩

/-- Equality is inherited by the remainder after removing a separated model. -/
theorem peel_equal {H : Hypergraph V} {D : Family V} (size : Uniform H.edges 4)
    (equal : 6*H.τ = H.vertices.card + 2*H.edges.card) (p : IsolatedModel H D) :
    6*(H.delete (ground D)).τ =
      (H.delete (ground D)).vertices.card + 2*(H.delete (ground D)).edges.card := by
  let R := H.delete (ground D)
  obtain ⟨S,_,hs,bs⟩ := cm_cover (ground D) D (fun e he => size e (p.sub he))
    (fun e he x hx => mem_biUnion.mpr ⟨e,he,hx⟩)
  obtain ⟨T,_,ht,tc⟩ := R.optimal
  have hu : Hits H.edges (S ∪ T) := by
    intro e he
    by_cases hd : e ∈ D
    · obtain ⟨x,hx,hs⟩ := hs e hd
      exact ⟨x,hx,mem_union_left _ hs⟩
    · have hr : e ∈ R.edges := by
        rw [show R.edges = H.edges \ D from edges_after_peel p]
        exact mem_sdiff.mpr ⟨he,hd⟩
      obtain ⟨x,hx,ht⟩ := ht e hr
      exact ⟨x,hx,mem_union_right _ ht⟩
  have hτ := (H.tau_le hu).trans (card_union_le S T)
  have er : R.edges.card + D.card = H.edges.card := by
    rw [show R.edges = H.edges \ D from edges_after_peel p,card_sdiff p.sub]
    have := card_le_card p.sub
    omega
  have vr : R.vertices.card + (ground D).card = H.vertices.card := by
    change (H.vertices \ ground D).card + _ = _
    rw [card_sdiff (ground_subset p.sub)]
    have := card_le_card (ground_subset p.sub)
    omega
  have up := cm R (H.delete_uniform _ size)
  change 6*R.τ = R.vertices.card + 2*R.edges.card
  omega

/-- Full equality classification as a finite partition of the carrier into
separated H4 and H6 edge families. -/
theorem cm_equal_partition (H : Hypergraph V) (size : Uniform H.edges 4)
    (equal : 6*H.τ = H.vertices.card + 2*H.edges.card) :
    ∃ B : Finset (Family V), B.biUnion id = H.edges ∧ B.biUnion ground = H.vertices ∧
      B.toSet.PairwiseDisjoint ground ∧ ∀ D ∈ B, CMModel D := by
  classical
  by_cases ne : H.edges.Nonempty
  · obtain ⟨D,p⟩ := cm_equal_component H size equal ne
    let R := H.delete (ground D)
    have eqr := peel_equal size equal p
    obtain ⟨B,be,bv,apart,models⟩ := cm_equal_partition R (H.delete_uniform _ size) eqr
    have er : R.edges = H.edges \ D := edges_after_peel p
    have vr : R.vertices = H.vertices \ ground D := rfl
    have apartD (F : Family V) (hF : F ∈ B) : Disjoint (ground D) (ground F) := by
      rw [disjoint_left]
      intro v hvD hvF
      have hr : v ∈ B.biUnion ground := mem_biUnion.mpr ⟨F,hF,hvF⟩
      rw [bv,vr] at hr
      exact (mem_sdiff.mp hr).2 hvD
    refine ⟨insert D B,?_,?_,?_,?_⟩
    · rw [biUnion_insert,be,er]
      exact union_sdiff_of_subset p.sub
    · rw [biUnion_insert,bv,vr]
      exact union_sdiff_of_subset (ground_subset p.sub)
    · intro F hF G hG uneq
      rcases mem_insert.mp hF with rfl|hf <;> rcases mem_insert.mp hG with rfl|hg
      · exact (uneq rfl).elim
      · exact apartD _ hg
      · exact (apartD _ hf).symm
      · exact apart hf hg uneq
    · intro F hF
      rcases mem_insert.mp hF with rfl|hf
      · exact p.model
      · exact models F hf
  · have empty := not_nonempty_iff_eq_empty.mp ne
    have cover : Hits H.edges ∅ := by intro e he; simp [empty] at he
    have zero := H.tau_le cover
    simp at zero
    have ev : H.vertices = ∅ := by
      apply card_eq_zero.mp
      rw [zero,empty,card_empty] at equal
      omega
    exact ⟨∅,by simp [empty],by simp [ev],by simp,by simp⟩
termination_by H.edges.card
decreasing_by
  change (H.delete (ground D)).edges.card < H.edges.card
  rw [edges_after_peel p,card_sdiff p.sub]
  have positive := card_pos.mpr (model_nonempty p.model)
  have sub := card_le_card p.sub
  omega

end SparseTuran.Matching
