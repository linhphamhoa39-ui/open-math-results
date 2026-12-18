import SparseTuran.HY.Deletion

namespace SparseTuran.HY

open Finset
variable {V : Type*} [DecidableEq V]

lemma support_mono {F G : Family V} (sub : F ⊆ G) : support F ⊆ support G := by
  intro x hx
  obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨e,sub he,xe⟩

private lemma inside_support {F : Family V} {e : Finset V} (he : e ∈ F) : e ⊆ support F :=
  fun _ hx => mem_biUnion.mpr ⟨e,he,hx⟩

/-- A bad subgraph of an edge-critical graph cannot meet precisely one outside edge. -/
theorem no_one_boundary_in_critical {C B : Hypergraph V} (crit : Critical C) (bad : Bad B)
    (sub : B.edges ⊆ C.edges) : (boundary C B.edges).card ≠ 1 := by
  intro hc
  obtain ⟨g,hg⟩ := card_eq_one.mp hc
  have mg : g ∈ boundary C B.edges := by simp [hg]
  obtain ⟨outside,touch⟩ := mem_filter.mp mg
  obtain ⟨eg,gb⟩ := mem_sdiff.mp outside
  obtain ⟨x,xg,xb⟩ := not_disjoint_iff.mp touch
  obtain ⟨e,eb,xe⟩ := mem_biUnion.mp xb
  obtain ⟨U,uv,hu,uc,xu⟩ := bad.critical.optimal_through eb xe
  obtain ⟨S,hs,sc⟩ := crit g eg
  have hitB : Hits B.edges (S ∩ B.vertices) := by
    intro d hd
    have dg : d ≠ g := fun eq => gb (eq ▸ hd)
    obtain ⟨z,zd,zs⟩ := hs d (sub hd) dg
    exact ⟨z,zd,mem_inter.mpr ⟨zs,B.contained _ hd zd⟩⟩
  have lb := B.tau_le hitB
  have hitC : Hits C.edges ((S \ B.vertices) ∪ U) := by
    intro d hd
    by_cases dg : d = g
    · exact ⟨x,dg ▸ xg,mem_union_right _ xu⟩
    by_cases db : d ∈ B.edges
    · obtain ⟨z,zd,zu⟩ := hu d db
      exact ⟨z,zd,mem_union_right _ zu⟩
    obtain ⟨z,zd,zs⟩ := hs d hd dg
    have zv : z ∉ B.vertices := by
      intro h
      have dm : d ∈ boundary C B.edges := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hd,db⟩,
        not_disjoint_iff.mpr ⟨z,zd,bad.full_support ▸ h⟩⟩
      exact dg (by simpa [hg] using dm)
    exact ⟨z,zd,mem_union_left _ (mem_sdiff.mpr ⟨zs,zv⟩)⟩
  have ub := (C.tau_le hitC).trans (card_union_le ..)
  have sum := card_sdiff_add_card_inter S B.vertices
  omega

lemma closed_edge_cases {H : Hypergraph V} {F : Family V} (closed : F ∈ blocks H 0)
    {e : Finset V} (he : e ∈ H.edges) : e ∈ F ∨ Disjoint e (support F) := by
  obtain ⟨_,_,hz⟩ := mem_blocks.mp closed
  by_cases hf : e ∈ F
  · exact Or.inl hf
  · right
    by_contra hn
    have hb : e ∈ boundary H F := mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,hf⟩,hn⟩
    simp [card_eq_zero.mp hz] at hb

lemma closed_contains_of_touch {H : Hypergraph V} {F G : Family V}
    (closed : F ∈ blocks H 0) (embedded : Embedded H G)
    (touch : ¬Disjoint (support F) (support G)) : G ⊆ F := by
  obtain ⟨sub,⟨B,hB,bE,bV⟩⟩ := embedded
  obtain ⟨x,xf,xg⟩ := not_disjoint_iff.mp touch
  have mono : EdgeConstant B (· ∈ support F) := by
    intro e he a ha b hb
    rcases closed_edge_cases closed (sub (bE ▸ he)) with ih|out
    · exact iff_of_true (inside_support ih ha) (inside_support ih hb)
    · exact iff_of_false (disjoint_left.mp out ha) (disjoint_left.mp out hb)
  have all (z : V) (hz : z ∈ B.vertices) : z ∈ support F :=
    (hB.connected _ mono x (bV ▸ xg) z hz).mp xf
  intro e he
  rcases closed_edge_cases closed (sub he) with ie|out
  · exact ie
  · have ihe : e ∈ B.edges := bE ▸ he
    obtain ⟨z,hz⟩ := B.nonempty e ihe
    exact (disjoint_left.mp out hz (all z (B.contained _ ihe hz))).elim

lemma blocks_as_embedded {H : Hypergraph V} {i : ℕ} {F : Family V} (h : F ∈ blocks H i) :
    Embedded H F := ⟨(mem_blocks.mp h).1,(mem_blocks.mp h).2.1⟩

lemma closed_apart {H : Hypergraph V} {F G : Family V}
    (hF : F ∈ blocks H 0) (hG : G ∈ blocks H 0) (hne : F ≠ G) :
    Disjoint (support F) (support G) := by
  by_contra n
  exact hne (Subset.antisymm (closed_contains_of_touch hG (blocks_as_embedded hF)
    (fun h => n h.symm)) (closed_contains_of_touch hF (blocks_as_embedded hG) n))

lemma closed_apart_one {H : Hypergraph V} {F G : Family V}
    (hF : F ∈ blocks H 0) (hG : G ∈ blocks H 1) : Disjoint (support F) (support G) := by
  by_contra hn
  obtain ⟨subF,⟨C,hC,cE,cV⟩,_⟩ := mem_blocks.mp hF
  obtain ⟨subG,⟨B,hB,bE,bV⟩,bound⟩ := mem_blocks.mp hG
  have sub := closed_contains_of_touch hF (blocks_as_embedded hG) hn
  have eq : boundary C G = boundary H G := by
    ext e
    simp only [boundary,mem_filter,mem_sdiff,cE]
    constructor
    · rintro ⟨⟨ef,eg⟩,touch⟩
      exact ⟨⟨subF ef,eg⟩,touch⟩
    · rintro ⟨⟨eh,eg⟩,touch⟩
      rcases closed_edge_cases hF eh with ef|out
      · exact ⟨⟨ef,eg⟩,touch⟩
      · exact (touch (out.mono_right (support_mono sub))).elim
  apply no_one_boundary_in_critical hC.critical hB (by simpa [bE,cE] using sub)
  simpa [bE,eq] using bound

end SparseTuran.HY
