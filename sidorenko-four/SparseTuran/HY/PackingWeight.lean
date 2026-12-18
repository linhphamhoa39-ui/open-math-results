import SparseTuran.HY.ClosedBlocks

namespace SparseTuran.HY

open Finset
variable {V : Type*} [DecidableEq V]

private lemma total_credit (H : Hypergraph V) (M : Finset (Family V)) :
    (∑ F ∈ M, credit H F) = 2 * (M.filter (fun F => (boundary H F).card = 0)).card +
      (M.filter (fun F => (boundary H F).card = 1)).card := by
  classical
  rw [Finset.card_filter,Finset.card_filter,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro F _
  unfold credit
  split_ifs <;> omega

/-- Isolated bad components and the one-boundary packing are compatible. -/
theorem correction_eq_weighted (H : Hypergraph V) :
    weightedCorrection H = 2 * b0 H + b1 H := by
  classical
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro M hM
    obtain ⟨hm,apart⟩ := mem_collections.mp hM
    have sub (i : ℕ) : M.filter (fun F => (boundary H F).card = i) ⊆ blocks H i := by
      intro F hf
      obtain ⟨iM,hi⟩ := mem_filter.mp hf
      obtain ⟨sub,hb⟩ := mem_candidates.mp (hm iM)
      exact mem_blocks.mpr ⟨sub,hb,hi⟩
    have pack : M.filter (fun F => (boundary H F).card = 1) ∈ packings H 1 := by
      apply mem_packings.mpr
      exact ⟨sub _,fun F hf G hg ne => apart F (mem_filter.mp hf).1 G (mem_filter.mp hg).1 ne⟩
    have b1ub := Finset.le_sup (f:=Finset.card) pack
    rw [total_credit]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_card (sub 0))) b1ub
  · have nonempty : (packings H 1).Nonempty := ⟨∅,mem_packings.mpr (by simp)⟩
    obtain ⟨M,hm,heq⟩ := exists_mem_eq_sup (packings H 1) nonempty Finset.card
    obtain ⟨mSub,mDis⟩ := mem_packings.mp hm
    have sep : Disjoint (blocks H 0) M := by
      apply disjoint_left.mpr
      intro F f0 fM
      have h0 := (mem_blocks.mp f0).2.2
      have h1 := (mem_blocks.mp (mSub fM)).2.2
      omega
    have combined : blocks H 0 ∪ M ∈ collections H := by
      apply mem_collections.mpr
      constructor
      · intro F hF
        rcases mem_union.mp hF with z|s
        · exact mem_candidates.mpr (blocks_as_embedded z)
        · exact mem_candidates.mpr (blocks_as_embedded (mSub s))
      · intro F hf G hg ne
        rcases mem_union.mp hf with z|s <;> rcases mem_union.mp hg with z'|s'
        · exact closed_apart z z' ne
        · exact closed_apart_one z (mSub s')
        · exact (closed_apart_one z' (mSub s)).symm
        · exact mDis F s G s' ne
    have sum0 : ∑ F ∈ blocks H 0, credit H F = (blocks H 0).card * 2 := by
      calc _ = ∑ _F ∈ blocks H 0, 2 := sum_congr rfl (fun F h => by simp [credit,(mem_blocks.mp h).2.2])
        _ = _ := by simp
    have sum1 : ∑ F ∈ M, credit H F = M.card := by
      calc _ = ∑ _F ∈ M, 1 := sum_congr rfl (fun F h => by simp [credit,(mem_blocks.mp (mSub h)).2.2])
        _ = _ := by simp
    have bound := Finset.le_sup (f:=fun L => ∑ F ∈ L, credit H F) combined
    dsimp only at bound
    rw [sum_union sep,sum0,sum1] at bound
    simpa [weightedCorrection,b0,b1,heq,Nat.mul_comm] using bound

/-- A single removed edge can generate at most one unit of exception correction
per vertex. The bound also applies when the removed edge is redundant. -/
theorem correction_delete {H K : Hypergraph V} {f : Finset V}
    (hk : K.edges = H.edges.erase f) :
    2*b0 K + b1 K ≤ 2*b0 H + b1 H + f.card := by
  simpa only [correction_eq_weighted] using weightedCorrection_delete hk

/-- Full potential monotonicity with the same vertex set and a removed edge of
size from two through four. -/
theorem phi_delete_edge {H K : Hypergraph V} {f : Finset V} (hf : f ∈ H.edges)
    (hv : K.vertices = H.vertices) (hk : K.edges = H.edges.erase f)
    (size : 2 ≤ f.card ∧ f.card ≤ 4) : phi K ≤ phi H := by
  have hbound := correction_delete hk
  have he := sum_erase_add H.edges (fun e => edgeWeight e.card) hf
  dsimp only at he
  have le : f.card ≤ edgeWeight f.card := by unfold edgeWeight; split_ifs <;> omega
  unfold phi weight
  rw [hk,hv]
  omega

end SparseTuran.HY
