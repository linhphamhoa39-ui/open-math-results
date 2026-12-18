import SparseTuran.HY.Middle.Positive
import SparseTuran.HY.Terminal.Reduction

namespace SparseTuran.HY
open Finset Hypergraph Terminal
variable {V : Type*} [DecidableEq V]

theorem MinimalFailure.cut_cost {H : Hypergraph V} (h : MinimalFailure H) (S : Finset V)
    (within : S ⊆ H.vertices) (used : S.Nonempty) {T : Finset V} (take : Hits (lost H S) T) :
    6*S.card + edgeSum (lost H S) < 24*T.card + (2*b0 (H.delete S)+b1 (H.delete S)) := by
  let K := H.delete S
  have sub : K.edges ⊆ H.edges := filter_subset _ _
  have union : (lost H S) ∪ K.edges = H.edges := sdiff_union_of_subset sub
  have weights : edgeSum (lost H S)+edgeSum K.edges=edgeSum H.edges := by
    unfold edgeSum
    rw [← sum_union (show Disjoint (lost H S) K.edges from disjoint_sdiff.symm),union]
  have ord : K.vertices.card + S.card = H.vertices.card := card_sdiff_add_card_eq_card within
  have ok : Admissible K := ⟨fun _ he => h.admissible.edge_size _ (sub he),fun z hz =>
    (card_le_card (filter_subset_filter (z ∈ ·) sub)).trans (h.admissible.degree z (mem_sdiff.mp hz).1)⟩
  have sizeE := card_le_card sub
  have pos := card_pos.mpr used
  have sm : size K < size H := by unfold size; omega
  obtain ⟨U,_,hu,uc⟩ := K.optimal
  have all : Hits H.edges (U∪T) := by
    rw [← union]
    intro e he
    rcases mem_union.mp he with l|r
    · exact hits_mono (Subset.refl _) subset_union_right take e l
    · exact hits_mono (Subset.refl _) subset_union_left hu e r
  have bd := (H.tau_le all).trans (card_union_le U T)
  have bad := h.insufficient ok sm (a:=T.card) (by omega)
  change 6*H.vertices.card+edgeSum H.edges+2*b0 H+b1 H <
       6*K.vertices.card+edgeSum K.edges+2*b0 K+b1 K+24*T.card at bad
  change _ < _+(2*b0 K+b1 K)
  omega

/-- One removed edge can touch surviving exceptional blocks only at v.
Two further removed edges cannot make any other block contribute. -/
theorem correction_thin_cut {H : Hypergraph V} (four : FourBoundary H)
    {S a b g : Finset V} (lost3 : lost H S ⊆ {a,b,g}) {v : V} (thin : a \ S ⊆ {v}) :
    2*b0 (H.delete S)+b1 (H.delete S) ≤ 2*b0 H+b1 H+2 := by
  let K := H.delete S
  apply correction_one_point H K v
  intro F emb away
  have allOld : Embedded H F := ⟨emb.1.trans (filter_subset _ _),emb.2⟩
  refine ⟨allOld,?_⟩
  have ext : boundary H F ⊆ insert b (insert g (boundary K F)) := by
    intro d hd
    obtain ⟨md,touch⟩ := mem_filter.mp hd
    obtain ⟨inH,out⟩ := mem_sdiff.mp md
    by_cases keep : d ∈ K.edges
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨mem_sdiff.mpr ⟨keep,out⟩,touch⟩))
    have gone := lost3 (mem_sdiff.mpr ⟨inH,keep⟩)
    rcases mem_insert.mp gone with rfl|rest
    · obtain ⟨z,za,zf⟩ := not_disjoint_iff.mp touch
      obtain ⟨f,hf,zz⟩ := mem_biUnion.mp zf
      have zs := (mem_sdiff.mp (K.contained f (emb.1 hf) zz)).2
      have eq := mem_singleton.mp (thin (mem_sdiff.mpr ⟨za,zs⟩))
      exact (away (eq ▸ zf)).elim
    · rcases mem_insert.mp rest with rfl|last
      · exact mem_insert_self ..
      · exact mem_insert_of_mem (mem_insert.mpr (Or.inl (mem_singleton.mp last)))
  have lc := card_le_card ext
  have := card_insert_le b (insert g (boundary K F))
  have := card_insert_le g (boundary K F)
  have := four F allOld
  unfold credit
  omega

def outsidePair (H : Hypergraph V) (a b : Finset V) : Family V :=
  ((H.edges.erase a).erase b).filter fun g => ¬ Disjoint g (a∩b)

theorem mixed_outside_le_one {H : Hypergraph V} (h : MinimalFailure H) (fb : FourBoundary H)
    {a b : Finset V} (ha : a ∈ H.edges) (hb : b ∈ H.edges) (sa : a.card=3) (sb : b.card=4)
    (sc : (a∩b).card=2) : (outsidePair H a b).card ≤ 1 := by
  have ab : a ≠ b := fun eq => by rw [eq,sb] at sa; omega
  have n : (a∩b).Nonempty := card_pos.mp (by omega)
  let K := (mergePatch ha hb n).graph
  have edit := merge_edges ha hb n
  change K.edges=_ at edit
  have cost := h.merge_cost_exact ha hb ab (by omega)
  change edgeWeight a.card + edgeWeight b.card < edgeWeight (a∩b).card + (2*b0 K+b1 K) at cost
  simp [sa,sb,sc,edgeWeight] at cost
  obtain ⟨F,emb,low⟩ := positive_block (K:=K) (by omega)
  have use := replacement_used edit fb emb low
  obtain ⟨sub,B,bad,edges,verts⟩ := emb
  have fB : a∩b ∈ B.edges := edges ▸ use
  have longer (e) (he : e ∈ B.edges) (se : 3 ≤ e.card) : e ∈ H.edges := by
    have inc := sub (edges ▸ he)
    rw [edit] at inc
    rcases mem_insert.mp inc with eq|old
    · rw [eq,sc] at se; omega
    · exact mem_of_mem_erase (mem_of_mem_erase old)
  obtain ⟨one,_,_,only⟩ := atom_of_no_long_overlap h fb longer bad fB sc
  have eq : a∩b=one := by simpa [only] using fB
  have Fone : F={a∩b} := edges.symm.trans (only.trans (congrArg singleton eq.symm))
  apply le_trans (card_le_card (show outsidePair H a b ⊆ boundary K F from ?_)) low
  intro e he
  obtain ⟨left,touch⟩ := mem_filter.mp he
  have not_common : e ≠ a∩b := by
    intro eab
    have eq := h.no_contained_edges (mem_of_mem_erase (mem_of_mem_erase left)) ha (eab ▸ inter_subset_left)
    rw [eq] at eab
    have := congrArg Finset.card eab
    omega
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨edit ▸ mem_insert_of_mem left,?_⟩,?_⟩
  · simpa [Fone] using not_common
  · simpa [Fone,support] using touch

end SparseTuran.HY
