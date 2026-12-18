import SparseTuran.HY.ThreeBoundary

namespace SparseTuran.HY
open Finset Terminal
variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- The primitive potential is even at every graph. -/
lemma weight_even (H : Hypergraph V) : ∃ n : ℕ, weight H = 2*n := by
  let half (e : Finset V) := if e.card = 2 then 5 else if e.card = 3 then 3 else 2
  refine ⟨3*H.vertices.card+∑ e ∈ H.edges, half e,?_⟩
  unfold weight
  rw [Nat.mul_add,Finset.mul_sum]
  congr 1
  · omega
  · apply sum_congr rfl
    intro d _
    simp only [half,edgeWeight]
    split_ifs <;> decide

/-- The deleted star must have enough correction to compensate the even primitive
weight of a minimal counterexample. -/
theorem MinimalFailure.pencil_bill {H : Hypergraph V} (m : MinimalFailure H) {x : V}
    (hx : x ∈ H.vertices) : 6 + edgeSum (H.pencil x) ≤
      22 + (2*b0 (H.delete {x})+b1 (H.delete {x})) := by
  let K := H.delete {x}
  have ok : Admissible K := ⟨fun g hg => m.admissible.edge_size g (mem_filter.mp hg).1,
    fun v hv => (card_le_card (filter_subset_filter _ (filter_subset ..))).trans
      (m.admissible.degree v (mem_sdiff.mp hv).1)⟩
  have vc := card_erase_add_one hx
  have dec : size K < size H := by
    have ec := card_le_card (show K.edges ⊆ H.edges from filter_subset ..)
    change (H.vertices \ {x}).card + K.edges.card < H.vertices.card + H.edges.card
    rw [sdiff_singleton_eq_erase]; omega
  have union : K.edges ∪ H.pencil x = H.edges := by
    ext d; simp [K,Hypergraph.delete,Hypergraph.pencil]; tauto
  have dis : Disjoint K.edges (H.pencil x) := disjoint_left.mpr (fun _ k p =>
    (disjoint_singleton_right.mp (mem_filter.mp k).2) (mem_filter.mp p).2)
  have sums : edgeSum K.edges + edgeSum (H.pencil x) = edgeSum H.edges := by
    unfold edgeSum; rw [← sum_union dis,union]
  have earn : weight K + 6 + edgeSum (H.pencil x) = weight H := by
    change 6*(H.vertices \ {x}).card + edgeSum K.edges + 6 + edgeSum (H.pencil x) = 6*H.vertices.card + edgeSum H.edges
    rw [sdiff_singleton_eq_erase]; omega
  have good := m.smaller K ok dec
  have bad := m.fails
  have tau := H.tau_delete {x}
  change H.τ ≤ ({x} : Finset V).card + K.τ at tau
  rw [card_singleton] at tau
  unfold Bound phi at bad good
  rw [m.b0_zero,m.b1_zero] at bad
  obtain ⟨n,eq⟩ := weight_even H
  change 6 + _ ≤ 22 + (2*b0 K+b1 K)
  omega

/-- Original boundary edges not surviving a star deletion must meet the
block away from the deleted centre. -/
theorem boundary_star {H : Hypergraph V} {x : V} {F : Family V}
    (emb : Embedded (H.delete {x}) F) :
    boundary H F ⊆ boundary (H.delete {x}) F ∪
      (H.pencil x).filter (fun d => ¬ Disjoint (d.erase x) (support F)) := by
  have sup := support_within emb.1
  intro d hd
  obtain ⟨dm,touch⟩ := mem_filter.mp hd
  obtain ⟨dh,nf⟩ := mem_sdiff.mp dm
  by_cases xd : x ∈ d
  · obtain ⟨z,zd,zf⟩ := not_disjoint_iff.mp touch
    have zx : z ≠ x := fun eq => (mem_sdiff.mp (sup zf)).2 (mem_singleton.mpr eq)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨dh,xd⟩,
      not_disjoint_iff.mpr ⟨z,mem_erase.mpr ⟨zx,zd⟩,zf⟩⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨dh,disjoint_singleton_right.mpr xd⟩,nf⟩,touch⟩)

/-- Double-counting star intersections bounds the total correction. A block
earning two must meet all three lost edges, including the two-edge through x. -/
theorem MinimalFailure.pair_star_charge {H : Hypergraph V} (m : MinimalFailure H) {x y : V}
    (pair : {x,y} ∈ H.edges) :
    2*(2*b0 (H.delete {x}) + b1 (H.delete {x})) ≤ 1 + ∑ d ∈ H.pencil x, (d.erase x).card := by
  classical
  let K := H.delete {x}
  let L := H.pencil x
  have pen : {x,y} ∈ L := mem_filter.mpr ⟨pair,by simp⟩
  have cap : L.card ≤ 3 := m.admissible.degree x (H.contained _ pair (by simp))
  have each (F : Family V) (ok : Embedded K F) :
      2*credit K F ≤ ((L.filter fun d => ¬Disjoint (d.erase x) (support F)).card)
        + (if y ∈ support F then 1 else 0) := by
    let A := L.filter (fun d => ¬ Disjoint (d.erase x) (support F))
    have old : Embedded H F := ⟨ok.1.trans (filter_subset ..),ok.2⟩
    have three := m.three_of_embedded F old
    have bound := (card_le_card (boundary_star ok)).trans (card_union_le ..)
    change (boundary H F).card ≤ (boundary K F).card + A.card at bound
    by_cases ys : y ∈ support F
    · simp only [ys,if_pos,credit]; change 2*(2-(boundary K F).card) ≤ A.card+1; omega
    · have no : {x,y} ∉ A := by
        intro am
        obtain ⟨z,zp,zs⟩ := not_disjoint_iff.mp (mem_filter.mp am).2
        have zpair := (mem_erase.mp zp).2
        rcases mem_insert.mp zpair with zx|zy
        · exact (mem_erase.mp zp).1 zx
        · exact ys ((mem_singleton.mp zy) ▸ zs)
      have sub : A ⊆ L.erase {x,y} := fun _ ha => mem_erase.mpr
        ⟨fun eq => no (eq ▸ ha),(mem_filter.mp ha).1⟩
      have le := card_le_card sub
      have ce := card_erase_add_one pen
      simp only [ys,if_false,credit,Nat.add_zero]
      change 2*(2-(boundary K F).card) ≤ A.card
      omega
  rw [← correction_eq_weighted]
  obtain ⟨M,mem,eq⟩ := exists_mem_eq_sup (s:=collections K) (f:=fun M => ∑ F ∈ M, credit K F)
    (show (collections K).Nonempty from ⟨∅,mem_collections.mpr ⟨empty_subset _,by simp [Apart]⟩⟩)
  change 2*(collections K).sup _ ≤ _
  rw [eq,Finset.mul_sum]
  obtain ⟨sub,apart⟩ := mem_collections.mp mem
  have bill := sum_le_sum (fun F hF => each F (mem_candidates.mp (sub hF)))
  rw [sum_add_distrib,← card_filter] at bill
  have ybill := touching_count apart ({y} : Finset V)
  simp only [disjoint_singleton_left,not_not,card_singleton] at ybill
  have accounting : (∑ F ∈ M, (L.filter fun d => ¬ Disjoint (d.erase x) (support F)).card) ≤
      ∑ d ∈ L, (d.erase x).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro d hd
    rw [← card_filter]
    exact touching_count apart (d.erase x)
  change (∑ F ∈ M, 2*credit K F) ≤ 1+∑ d ∈ L, (d.erase x).card
  omega

end SparseTuran.HY
