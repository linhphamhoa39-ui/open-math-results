import SparseTuran.HY.BadValence

namespace SparseTuran.HY
open Finset
variable {V : Type*} [DecidableEq V]

/-- Drop arbitrary edges without deleting points. -/
def omitEdges (H : Hypergraph V) (F : Family V) : Hypergraph V where
  vertices := H.vertices
  edges := H.edges \ F
  contained := fun _ he => H.contained _ (mem_sdiff.mp he).1
  nonempty := fun _ he => H.nonempty _ (mem_sdiff.mp he).1

theorem phi_omit_edges {H : Hypergraph V} (ok : Admissible H) (F : Family V) :
    phi (omitEdges H F) ≤ phi H := by
  induction F using Finset.induction_on with
  | empty =>
    have same : omitEdges H ∅ = H := by cases H; simp [omitEdges]
    simp [same]
  | @insert d F fresh ih =>
    by_cases dh : d ∈ H.edges
    · have dm : d ∈ (omitEdges H F).edges := mem_sdiff.mpr ⟨dh,fresh⟩
      have eq : (omitEdges H (insert d F)).edges = (omitEdges H F).edges.erase d := by
        ext g; simp [omitEdges,mem_erase]; tauto
      exact (phi_delete_edge (K:=omitEdges H (insert d F)) dm rfl eq (ok.edge_size _ dh)).trans ih
    · have eq : omitEdges H (insert d F) = omitEdges H F := by
        unfold omitEdges
        congr 1
        ext g
        simp only [mem_sdiff,mem_insert,not_or]
        aesop
      simpa only [eq] using ih

theorem delete_admissible {H : Hypergraph V} (m : Admissible H) (X : Finset V) :
    Admissible (H.delete X) := ⟨fun d hd => m.edge_size d (mem_filter.mp hd).1,
    fun x hx => (card_le_card (filter_subset_filter _ (filter_subset ..))).trans
      (m.degree x (mem_sdiff.mp hx).1)⟩

theorem split_off_block {H R : Hypergraph V} (bad : Bad R) (inside : R.edges ⊆ H.edges) :
    Split (omitEdges H (boundary H R.edges)) R (H.delete R.vertices) := by
  have sub : R.vertices ⊆ H.vertices := bad.full_support ▸ support_within inside
  constructor
  · change H.vertices = R.vertices ∪ (H.vertices \ R.vertices)
    rw [union_comm,sdiff_union_of_subset sub]
  · ext g
    constructor
    · intro hg
      obtain ⟨gh,out⟩ := mem_sdiff.mp hg
      by_cases gr : g∈R.edges
      · exact mem_union_left _ gr
      have dis : Disjoint g R.vertices := by
        by_contra touch
        exact out (mem_filter.mpr ⟨mem_sdiff.mpr ⟨gh,gr⟩,bad.full_support ▸ touch⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨gh,dis⟩)
    · intro hg
      rcases mem_union.mp hg with gr|gk
      · exact mem_sdiff.mpr ⟨inside gr,fun b => (mem_sdiff.mp (mem_filter.mp b).1).2 gr⟩
      · obtain ⟨gh,dis⟩ := mem_filter.mp gk
        exact mem_sdiff.mpr ⟨gh,fun b => (mem_filter.mp b).2 (bad.full_support ▸ dis)⟩
  · exact disjoint_left.mpr fun _ r k => (mem_sdiff.mp k).2 r

/-- An outside edge is free when all other boundary edges can be covered by
one minimum transversal of the block. -/
def FreeEdge (H B : Hypergraph V) (d : Finset V) : Prop :=
  ∃ S : Finset V, Hits B.edges S ∧ S.card ≤ B.τ ∧ Hits ((boundary H B.edges).erase d) S

/-- An optimum of the complement must avoid every free edge, since its point
would give a transversal attaining the sum of the two independent minima. -/
theorem MinimalFailure.avoid_free {H B : Hypergraph V} (m : MinimalFailure H)
    (bad : Bad B) (inside : B.edges ⊆ H.edges) {d : Finset V} (free : FreeEdge H B d)
    {T : Finset V} (hit : Hits (H.delete B.vertices).edges T) (cost : T.card ≤ (H.delete B.vertices).τ) :
    Disjoint T d := by
  let K := H.delete B.vertices
  by_contra meet
  obtain ⟨x,xt,xd⟩ := not_disjoint_iff.mp meet
  obtain ⟨S,hs,sc,outer⟩ := free
  have joint : Hits H.edges (S ∪ T) := by
    intro g hg
    by_cases gr : g ∈ B.edges
    · obtain ⟨z,zg,zs⟩ := hs _ gr
      exact ⟨z,zg,mem_union_left _ zs⟩
    by_cases bd : g ∈ boundary H B.edges
    · by_cases gd : g=d
      · exact ⟨x,gd ▸ xd,mem_union_right _ xt⟩
      · obtain ⟨z,zg,zs⟩ := outer _ (mem_erase.mpr ⟨gd,bd⟩)
        exact ⟨z,zg,mem_union_left _ zs⟩
    have dis : Disjoint g B.vertices := by
      by_contra t
      exact bd (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hg,gr⟩,bad.full_support ▸ t⟩)
    obtain ⟨z,zg,zt⟩ := hit _ (mem_filter.mpr ⟨hg,dis⟩)
    exact ⟨z,zg,mem_union_right _ zt⟩
  have bound := (H.tau_le joint).trans ((card_union_le ..).trans (Nat.add_le_add sc cost))
  have split := split_off_block bad inside
  have lower := split.phi_le.trans (phi_omit_edges m.admissible _)
  have vc : B.vertices ⊆ H.vertices := bad.full_support ▸ support_within inside
  have pc := card_pos.mpr bad.vertices_nonempty
  have num := card_sdiff_add_card_eq_card vc
  have ep := card_le_card (show K.edges ⊆ H.edges from filter_subset ..)
  have small : size K < size H := by
    change (H.vertices \ B.vertices).card + K.edges.card < H.vertices.card + H.edges.card
    omega
  have high := m.smaller K (delete_admissible m.admissible _) small
  have bb := bad.bound
  have fail := m.fails
  unfold Bound at *
  change H.τ ≤ B.τ + K.τ at bound
  change phi B + phi K ≤ phi H at lower
  omega

end SparseTuran.HY
