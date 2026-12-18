import SparseTuran.HY.PairEnd.Frame
import SparseTuran.HY.BadValence
import SparseTuran.HY.Terminal.Patch

namespace SparseTuran.HY.PairEnd

open Finset Terminal
variable {V : Type*} [DecidableEq V] {H K : Hypergraph V}

/-- The surviving original blocks avoid every deleted two-edge, by Claim 6.
A lost original boundary can be charged to an incidence outside their union. -/
theorem correction_slots (fail : MinimalFailure H) (gone shorts add : Family V)
    (edit : K.edges = (H.edges \ (gone ∪ shorts)) ∪ add)
    (pairs : ∀ d ∈ shorts, d ∈ H.edges ∧ d.card=2) :
    2*b0 K+b1 K ≤ 2*add.card + ∑ e ∈ gone, (e \ support shorts).card := by
  classical
  rw [← correction_eq_weighted]
  apply Finset.sup_le
  intro M hM
  obtain ⟨cand,apart⟩ := mem_collections.mp hM
  let P := support shorts
  have emb (F : Family V) (hF : F ∈ M) := mem_candidates.mp (cand hF)
  have one (F : Family V) (hF : F ∈ M) : credit K F ≤
      2*(F∩add).card + ∑ e ∈ gone, (support F ∩ (e \ P)).card := by
    by_cases new : (F∩add).Nonempty
    · have pos := card_pos.mpr new
      unfold credit
      omega
    have old (d : Finset V) (hd : d ∈ F) : d ∈ H.edges \ (gone∪shorts) := by
      have inc := edit ▸ (emb F hF).1 hd
      exact (mem_union.mp inc).resolve_right (fun inA => new ⟨d,mem_inter.mpr ⟨hd,inA⟩⟩)
    have sub : F ⊆ H.edges := fun d hd => (mem_sdiff.mp (old d hd)).1
    obtain ⟨_,B,bad,eq,vertices⟩ := emb F hF
    have dis : Disjoint (support F) P := by
      rw [disjoint_left]
      intro v vf vp
      obtain ⟨d,hd,vd⟩ := mem_biUnion.mp vp
      have out : d ∉ F := fun h => (mem_sdiff.mp (old d h)).2 (mem_union_right _ hd)
      have protect := fail.pair_avoids_bad bad (eq.symm ▸ sub) (pairs d hd).1 (pairs d hd).2
        (eq.symm ▸ out)
      exact disjoint_left.mp protect vd (vertices.symm ▸ vf)
    let lostB := (boundary H F).filter (· ∈ gone)
    have boundarySub : boundary H F ⊆ boundary K F ∪ lostB := by
      intro e he
      by_cases eg : e ∈ gone
      · exact mem_union_right _ (mem_filter.mpr ⟨he,eg⟩)
      obtain ⟨out,touch⟩ := mem_filter.mp he
      have es : e ∉ shorts := fun h => by
        obtain ⟨v,ve,vf⟩ := not_disjoint_iff.mp touch
        exact disjoint_left.mp dis vf (mem_biUnion.mpr ⟨e,h,ve⟩)
      apply mem_union_left
      apply mem_filter.mpr
      refine ⟨mem_sdiff.mpr ⟨?_,(mem_sdiff.mp out).2⟩,touch⟩
      rw [edit]
      exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp out).1,by simp [eg,es]⟩)
    have touch (e : Finset V) (he : e ∈ lostB) : 1 ≤ (support F ∩ (e \ P)).card := by
      obtain ⟨v,ve,vf⟩ := not_disjoint_iff.mp (mem_filter.mp (mem_filter.mp he).1).2
      exact card_pos.mpr ⟨v,mem_inter.mpr ⟨vf,mem_sdiff.mpr ⟨ve,disjoint_left.mp dis vf⟩⟩⟩
    have localCharge := sum_le_sum (s:=lostB) touch
    rw [sum_const_nat (fun _ _ => rfl),Nat.mul_one] at localCharge
    have lc : lostB ⊆ gone := fun e he => (mem_filter.mp he).2
    have bill := sum_le_sum_of_subset_of_nonneg lc (f:=fun e => (support F ∩ (e \ P)).card)
      (fun _ _ _ => Nat.zero_le _)
    dsimp only at bill
    have size := (card_le_card boundarySub).trans (card_union_le _ _)
    have high := fail.three_of_embedded F ⟨sub,B,bad,eq,vertices⟩
    unfold credit
    omega
  have charge := sum_le_sum one
  rw [sum_add_distrib,←mul_sum,sum_comm (s:=M) (t:=gone)] at charge
  have edgeCount : ∑ F ∈ M, (F∩add).card ≤ add.card := by
    rw [←card_biUnion]
    · exact card_le_card (biUnion_subset.mpr (fun _ _ => inter_subset_right))
    · intro F hF G hG ne
      apply disjoint_left.mpr
      intro e ef eg
      obtain ⟨v,hv⟩ := K.nonempty e ((emb F hF).1 (mem_inter.mp ef).1)
      exact disjoint_left.mp (apart F hF G hG ne)
        (mem_biUnion.mpr ⟨e,(mem_inter.mp ef).1,hv⟩) (mem_biUnion.mpr ⟨e,(mem_inter.mp eg).1,hv⟩)
  have byEdge (e : Finset V) :
      ∑ F ∈ M, (support F ∩ (e \ P)).card ≤ (e \ P).card := by
    rw [←card_biUnion]
    · exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)
    · intro F hF G hG ne
      exact (apart F hF G hG ne).mono inter_subset_left inter_subset_left
  have slots := sum_le_sum (s:=gone) (fun e _ => byEdge e)
  change _ ≤ 2*add.card + ∑ e ∈ gone, (e \ P).card
  omega

end SparseTuran.HY.PairEnd
