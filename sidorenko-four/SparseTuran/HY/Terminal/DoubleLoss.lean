import SparseTuran.HY.Terminal.Charges

namespace SparseTuran.HY.Terminal

open Finset

variable {V : Type*} [DecidableEq V]

/-- Shrinking a four-edge by one or two points, while no triple shrinks,
costs at most four units per removed incidence including all potential
correction from the newly created two-edges. -/
theorem forbid_double_quad {H : Hypergraph V} (fail : MinimalFailure H) (lin : Linear H)
    (sz : LegalSizes H) (X Y : Finset V) (sub : X∪Y ⊆ H.vertices) (used : (X∪Y).Nonempty)
    (twoloss : ∀ e ∈ (H.delete X).edges, (e∩Y).card ≤ 2)
    (four : ∀ y ∈ Y, ∀ e ∈ (H.delete X).pencil y, e.card = 4)
    (pay : 24*X.card + (∑ y ∈ Y, 4*(quads H y).card) ≤ 6*(X∪Y).card + edgeSum (lost H X)) :
    False := by
  classical
  have localSize (e : Finset V) (he : e ∈ (H.delete X).edges) :
      e ∩ Y = ∅ ∨ e.card = 4 := by
    by_cases empty : (e∩Y).Nonempty
    · obtain ⟨y,hy⟩ := empty
      exact Or.inr (four y (mem_inter.mp hy).2 e (mem_filter.mpr ⟨he,(mem_inter.mp hy).1⟩))
    · exact Or.inl (not_nonempty_iff_eq_empty.mp empty)
  have room : Room H X Y := by
    intro e he
    have cut := card_sdiff_add_card_inter e Y
    have max' := twoloss e he
    rcases localSize e he with clear|quad
    · have s := sz e (mem_filter.mp he).1
      rw [clear,card_empty] at cut
      omega
    · omega
  let K := reduced H X Y room
  let active := (H.delete X).edges
  let small := active.filter fun e => (e \ Y).card = 2
  have corr : 2*b0 K + b1 K ≤ 2*(Short K 2).card := by
    apply correction_at_most
    intro F hF
    obtain ⟨d,hd,ds,rfl⟩ := embedded_linear (linear_reduce lin X Y room.can) hF
    exact ⟨d,mem_inter.mpr ⟨mem_singleton_self _,mem_filter.mpr ⟨hd,ds⟩⟩⟩
  have same : Short K 2 = small.image (· \ Y) := by
    ext e
    constructor
    · intro h
      obtain ⟨he,two⟩ := mem_filter.mp h
      obtain ⟨d,hd,rfl⟩ := mem_image.mp he
      exact mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,two⟩,rfl⟩
    · intro h
      obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hd).1,(mem_filter.mp hd).2⟩
  rw [same] at corr
  have keycard := card_image_le (s := small) (f := (· \ Y))
  have ec : (∑ e ∈ active, if (e \ Y).card = 2 then 2 else 0) = 2*small.card := by
    rw [← sum_filter,sum_const_nat (fun _ _ => rfl),Nat.mul_comm]
  have each (e : Finset V) (he : e ∈ active) :
      (if (e \ Y).card = 2 then 2 else 0) + damage Y e ≤
        ∑ y ∈ Y, if y ∈ e then 4 else 0 := by
    have f : Y.filter (fun y => y ∈ e) = e ∩ Y := by ext v; simp [and_comm]
    rw [← sum_filter,f,sum_const_nat (fun _ _ => rfl)]
    have max' := twoloss e he
    have cut := card_sdiff_add_card_inter e Y
    rcases localSize e he with clear|quad
    · rw [clear,card_empty] at cut ⊢
      have s := sz e (mem_filter.mp he).1
      unfold damage edgeWeight
      split_ifs <;> omega
    · unfold damage edgeWeight
      rw [quad]
      split_ifs <;> omega
  have bill := sum_le_sum each
  rw [sum_add_distrib,ec,sum_comm] at bill
  have cost (y : V) (hy : y ∈ Y) :
      (∑ e ∈ active, if y ∈ e then 4 else 0) ≤ 4*(quads H y).card := by
    have subset : (H.delete X).pencil y ⊆ quads H y := by
      intro e he
      obtain ⟨hd,ye⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hd).1,ye⟩,four y hy e he⟩
    rw [← sum_filter,sum_const_nat (fun _ _ => rfl)]
    have h := card_le_card subset
    change (active.filter (fun e => y ∈ e)).card ≤ _ at h
    omega
  have final := sum_le_sum cost
  apply forbidden fail lin X Y sub used room corr
  change 24*X.card + 2*(small.image (· \ Y)).card + ∑ e ∈ active, damage Y e ≤ _
  omega

end SparseTuran.HY.Terminal
