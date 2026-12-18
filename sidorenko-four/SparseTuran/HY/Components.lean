import SparseTuran.HY.Minimal

namespace SparseTuran.HY

open Finset
variable {V : Type*} [DecidableEq V]

/-- A split into disjoint vertex sets and their respective edges. -/
structure Split (H P Q : Hypergraph V) : Prop where
  vertices : H.vertices = P.vertices ∪ Q.vertices
  edges : H.edges = P.edges ∪ Q.edges
  apart : Disjoint P.vertices Q.vertices

private lemma Split.edges_apart {H P Q : Hypergraph V} (s : Split H P Q) :
    Disjoint P.edges Q.edges := by
  apply disjoint_left.mpr
  intro e ep eq
  obtain ⟨x,hx⟩ := P.nonempty e ep
  exact disjoint_left.mp s.apart (P.contained _ ep hx) (Q.contained _ eq hx)

lemma Split.flip {H P Q : Hypergraph V} (s : Split H P Q) : Split H Q P :=
  ⟨s.vertices.trans (union_comm ..),s.edges.trans (union_comm ..),s.apart.symm⟩

lemma support_within {P : Hypergraph V} {F : Family V} (sub : F ⊆ P.edges) :
    support F ⊆ P.vertices := by
  intro x hx
  obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx
  exact P.contained _ (sub he) xe

private lemma Split.boundary {H P Q : Hypergraph V} (s : Split H P Q) {F : Family V}
    (sub : F ⊆ P.edges) : HY.boundary H F = HY.boundary P F := by
  ext e
  simp only [HY.boundary,mem_filter,mem_sdiff,s.edges,mem_union]
  constructor
  · rintro ⟨⟨ep|eq,ef⟩,touch⟩
    · exact ⟨⟨ep,ef⟩,touch⟩
    · exact (touch (s.apart.symm.mono (Q.contained _ eq) (support_within sub))).elim
  · rintro ⟨⟨ep,ef⟩,touch⟩
    exact ⟨⟨Or.inl ep,ef⟩,touch⟩

private lemma Split.collection_union {H P Q : Hypergraph V} (s : Split H P Q)
    {L R : Finset (Family V)} (hl : L ∈ collections P) (hr : R ∈ collections Q) :
    L ∪ R ∈ collections H ∧ Disjoint L R := by
  obtain ⟨lp,ld⟩ := mem_collections.mp hl
  obtain ⟨rq,rd⟩ := mem_collections.mp hr
  have apart {A B : Family V} (ha : A ∈ L) (hb : B ∈ R) : Disjoint (support A) (support B) :=
    s.apart.mono (support_within (mem_candidates.mp (lp ha)).1) (support_within (mem_candidates.mp (rq hb)).1)
  constructor
  · apply mem_collections.mpr
    constructor
    · intro A hA
      apply mem_candidates.mpr
      rcases mem_union.mp hA with a|a
      · obtain ⟨sub,emb⟩ := mem_candidates.mp (lp a)
        exact ⟨fun e he => s.edges ▸ mem_union_left _ (sub he),emb⟩
      · obtain ⟨sub,emb⟩ := mem_candidates.mp (rq a)
        exact ⟨fun e he => s.edges ▸ mem_union_right _ (sub he),emb⟩
    · intro A a B b ne
      rcases mem_union.mp a with a|a <;> rcases mem_union.mp b with b|b
      · exact ld _ a _ b ne
      · exact apart a b
      · exact (apart b a).symm
      · exact rd _ a _ b ne
  · apply disjoint_left.mpr
    intro F hL hR
    obtain ⟨G,hB,gE,gV⟩ := (mem_candidates.mp (lp hL)).2
    have dis := apart hL hR
    have hn : (support F).Nonempty := by
      cases hB with
      | atom ha =>
        obtain ⟨e,ce,ev,_⟩ := ha
        rw [← gV,ev]
        exact card_pos.mp (by omega)
      | @fork _ _ e x y _ op => rw [← gV,op.vertices]; exact insert_nonempty ..
      | @join _ _ _ e f x _ _ op => rw [← gV,op.vertices]; exact insert_nonempty ..
    exact hn.ne_empty (disjoint_self.mp dis)

private lemma achieves (H : Hypergraph V) : ∃ M ∈ collections H,
    weightedCorrection H = ∑ F ∈ M, credit H F := by
  apply exists_mem_eq_sup
  exact ⟨∅,mem_collections.mpr ⟨empty_subset _,by simp [Apart]⟩⟩

/-- The potential is superadditive over independent components. -/
theorem Split.phi_le {H P Q : Hypergraph V} (s : Split H P Q) : phi P + phi Q ≤ phi H := by
  obtain ⟨L,hl,lv⟩ := achieves P
  obtain ⟨R,hr,rv⟩ := achieves Q
  obtain ⟨union,dis⟩ := s.collection_union hl hr
  have full := Finset.le_sup (f:=fun M => ∑ F ∈ M, credit H F) union
  change (∑ F ∈ L ∪ R, credit H F) ≤ weightedCorrection H at full
  have same {A B : Hypergraph V} (sp : Split H A B) {M : Finset (Family V)} (hm : M ∈ collections A) :
      ∑ F ∈ M, credit H F = ∑ F ∈ M, credit A F := by
    apply sum_congr rfl
    intro F hF
    simp [credit,sp.boundary (mem_candidates.mp ((mem_collections.mp hm).1 hF)).1]
  rw [sum_union dis,same s hl,same s.flip hr,← lv,← rv] at full
  rw [correction_eq_weighted,correction_eq_weighted,correction_eq_weighted] at full
  unfold phi weight
  rw [s.vertices,card_union_of_disjoint s.apart,s.edges,sum_union s.edges_apart]
  omega

lemma Split.tau_le {H P Q : Hypergraph V} (s : Split H P Q) : H.τ ≤ P.τ + Q.τ := by
  obtain ⟨S,_,hs,sc⟩ := P.optimal
  obtain ⟨T,_,ht,tc⟩ := Q.optimal
  have hit : Hits H.edges (S ∪ T) := by
    intro e he
    rw [s.edges] at he
    rcases mem_union.mp he with p|q
    · obtain ⟨z,ze,zs⟩ := hs _ p
      exact ⟨z,ze,mem_union_left _ zs⟩
    · obtain ⟨z,ze,zt⟩ := ht _ q
      exact ⟨z,ze,mem_union_right _ zt⟩
  have := (H.tau_le hit).trans (card_union_le ..)
  omega

lemma Bad.vertices_nonempty {B : Hypergraph V} (h : Bad B) : B.vertices.Nonempty := by
  cases h with
  | atom ha => obtain ⟨e,he,hv,_⟩ := ha; rw [hv]; exact card_pos.mp (by omega)
  | fork _ op => rw [op.vertices]; exact insert_nonempty ..
  | join _ _ op => rw [op.vertices]; exact insert_nonempty ..

lemma Bad.bound {B : Hypergraph V} (h : Bad B) : Bound B := by
  have self : B.edges ∈ blocks B 0 := by
    apply mem_blocks.mpr
    exact ⟨Subset.rfl,⟨B,h,rfl,h.full_support⟩,by simp [boundary]⟩
  have pos : 0 < b0 B := card_pos.mpr ⟨_,self⟩
  have exactWeight := h.exact
  unfold Bound phi
  omega

lemma Split.admissible_left {H P Q : Hypergraph V} (s : Split H P Q) (h : Admissible H) :
    Admissible P := by
  have es : P.edges ⊆ H.edges := s.edges ▸ subset_union_left
  refine ⟨fun e he => h.edge_size e (es he),?_⟩
  intro x hx
  apply le_trans _ (h.degree x (s.vertices ▸ mem_union_left _ hx))
  exact card_le_card (filter_subset_filter _ es)

lemma Split.smaller_left {H P Q : Hypergraph V} (s : Split H P Q) (hq : Q.vertices.Nonempty) :
    size P < size H := by
  have vc : H.vertices.card = P.vertices.card + Q.vertices.card := s.vertices ▸ card_union_of_disjoint s.apart
  have ec : H.edges.card = P.edges.card + Q.edges.card := s.edges ▸ card_union_of_disjoint s.edges_apart
  have hp := card_pos.mpr hq
  unfold size; omega

lemma Split.combine_bounds {H P Q : Hypergraph V} (s : Split H P Q) (bp : Bound P) (bq : Bound Q) :
    Bound H := by
  have wt := s.phi_le
  have tc := s.tau_le
  unfold Bound at *
  omega

/-- Claim 2(b). An isolated bad component pays its full transversal cost. -/
theorem MinimalFailure.no_zero_blocks {H : Hypergraph V} (h : MinimalFailure H) :
    blocks H 0 = ∅ := by
  apply eq_empty_of_forall_not_mem
  intro F hf
  obtain ⟨sub,⟨B,bad,be,bv⟩,_⟩ := mem_blocks.mp hf
  let Q := H.delete B.vertices
  have vertexSub : B.vertices ⊆ H.vertices := bv ▸ support_within sub
  have split : Split H B Q := by
    constructor
    · change H.vertices = B.vertices ∪ (H.vertices \ B.vertices)
      ext z; simp; tauto
    · ext e
      constructor
      · intro he
        rcases closed_edge_cases hf he with ib|out
        · exact mem_union_left _ (be ▸ ib)
        · exact mem_union_right _ (mem_filter.mpr ⟨he,bv ▸ out⟩)
      · intro he
        rcases mem_union.mp he with ib|iq
        · exact sub (be ▸ ib)
        · exact (mem_filter.mp iq).1
    · exact disjoint_left.mpr (fun _ ib iq => (mem_sdiff.mp iq).2 ib)
  have goodQ := h.smaller Q (split.flip.admissible_left h.admissible)
    (split.flip.smaller_left bad.vertices_nonempty)
  exact h.fails (split.combine_bounds bad.bound goodQ)

theorem MinimalFailure.b0_zero {H : Hypergraph V} (h : MinimalFailure H) : b0 H = 0 := by
  simp [b0,h.no_zero_blocks]

/-- Claim 2(a). A nonconstant edge-constant coloring splits the transversal
problem and the exception packing into independent smaller problems. -/
theorem MinimalFailure.connected {H : Hypergraph V} (h : MinimalFailure H) : Connected H := by
  classical
  intro C hc a ha b hb
  by_contra hn
  let S := H.vertices.filter C
  let T := H.vertices.filter (fun z => ¬ C z)
  let P := H.delete T
  let Q := H.delete S
  have pv : P.vertices = S := by ext z; simp [P,Hypergraph.delete,S,T]; tauto
  have qv : Q.vertices = T := by ext z; simp [Q,Hypergraph.delete,S,T]; tauto
  have pne : P.vertices.Nonempty := by
    rw [pv]; by_cases aa : C a
    · exact ⟨a,mem_filter.mpr ⟨ha,aa⟩⟩
    · exact ⟨b,mem_filter.mpr ⟨hb,by tauto⟩⟩
  have qne : Q.vertices.Nonempty := by
    rw [qv]; by_cases aa : C a
    · exact ⟨b,mem_filter.mpr ⟨hb,by tauto⟩⟩
    · exact ⟨a,mem_filter.mpr ⟨ha,aa⟩⟩
  have s : Split H P Q := by
    constructor
    · rw [pv,qv]; ext z; simp [S,T]; tauto
    · ext e
      constructor
      · intro he
        by_cases ex : ∃ v ∈ e, C v
        · obtain ⟨v,ve,cv⟩ := ex
          apply mem_union_left
          exact mem_filter.mpr ⟨he,disjoint_left.mpr fun u ue ut =>
            (mem_filter.mp ut).2 ((hc e he v ve u ue).mp cv)⟩
        · apply mem_union_right
          exact mem_filter.mpr ⟨he,disjoint_left.mpr fun u ue us => ex ⟨u,ue,(mem_filter.mp us).2⟩⟩
      · intro he
        rcases mem_union.mp he with l|r
        · exact (mem_filter.mp l).1
        · exact (mem_filter.mp r).1
    · rw [pv,qv]
      exact disjoint_left.mpr (fun z sz tz => (mem_filter.mp tz).2 (mem_filter.mp sz).2)
  exact h.fails (s.combine_bounds
    (h.smaller P (s.admissible_left h.admissible) (s.smaller_left qne))
    (h.smaller Q (s.flip.admissible_left h.admissible) (s.flip.smaller_left pne)))

end SparseTuran.HY
