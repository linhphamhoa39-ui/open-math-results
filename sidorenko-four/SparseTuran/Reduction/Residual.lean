import SparseTuran.Reduction.Shrink
import SparseTuran.Matching.Hypergraph

namespace SparseTuran.Hypergraph

open Finset
variable {V : Type*} [DecidableEq V]

/-- A family of the exact size whose transversal would contradict the prediction. -/
structure Witness (m : ℕ) (H : Hypergraph V) : Prop where
  positive : 0 < m
  four : Uniform H.edges 4
  order : H.vertices.card = 7*m+3
  size : H.edges.card = 7*m+2
  hard : 3*m+1 ≤ H.τ

structure Tight (m : ℕ) (H : Hypergraph V) (C : Finset V) : Prop where
  size : (H.delete C).edges.card + 4*C.card = H.edges.card
  supported : (H.delete C).trim.vertices = (H.delete C).vertices
  alternatives : C.card = m ∨ C.card+1 = m

/-- The two inequalities force equality in all degree-four deletions and
rule out isolated residual points, irrespective of the greedy choices. -/
theorem reduction_tight (bh : HY.MixedBound V) {m : ℕ} {H : Hypergraph V}
    (w : Witness m H) {C : Finset V} (hc : Reduction H C) : Tight m H C := by
  let R := H.delete C
  let J := R.trim
  have order : R.vertices.card+C.card = H.vertices.card := card_sdiff_add_card_eq_card hc.within
  have left : J.vertices ⊆ R.vertices := R.trim_within
  have card := card_le_card left
  have sub : J.Subcubic := fun x hx => hc.subcubic x (left hx)
  have u : Uniform J.edges 4 := H.delete_uniform C w.four
  have b₁ := Matching.cm J u
  have b₂ := HY.subcubic_four_bound bh u sub
  have lift := H.tau_delete C
  have jt : J.τ = R.τ := trim_tau _
  have sz : J.edges.card = R.edges.card := rfl
  change H.τ ≤ C.card + R.τ at lift
  have removed : R.edges.card+4*C.card ≤ H.edges.card := hc.removed
  obtain ⟨ht,hi,halt⟩ := arithmetic (m:=m) (c:=C.card)
    (t:=H.edges.card-(R.edges.card+4*C.card)) (i:=R.vertices.card-J.vertices.card)
    (n:=J.vertices.card) (e:=J.edges.card) (κ:=J.τ)
    (by have := w.order; omega) (by have := w.size; omega) (by have := w.hard; omega) b₁ b₂
  have undropped : R.vertices.card ≤ J.vertices.card := by omega
  exact ⟨by change R.edges.card+_=_; omega,eq_of_subset_of_card_le left undropped,halt⟩

theorem degree_le_four (bh : HY.MixedBound V) {m : ℕ} {H : Hypergraph V}
    (w : Witness m H) {x : V} (hx : x ∈ H.vertices) : H.degree x ≤ 4 := by
  by_contra! high
  obtain ⟨C,hC⟩ := reduction_exists (H.delete {x})
  obtain ⟨within,sub,removed⟩ := extend_step H x hx hC
  have nx : x ∉ C := fun h => (mem_sdiff.mp (hC.within h)).2 (by simp)
  have card := card_insert_of_not_mem nx
  have hc : Reduction H (insert x C) := ⟨within,sub,by rw [card]; omega⟩
  have eq := (reduction_tight bh w hc).size
  rw [card] at eq
  omega

theorem residual_degrees (bh : HY.MixedBound V) {m : ℕ} {H : Hypergraph V}
    (w : Witness m H) {C : Finset V} (hc : Reduction H C) (x : V)
    (hx : x ∈ (H.delete C).vertices) : (H.delete C).degree x = 2 ∨ (H.delete C).degree x = 3 := by
  let R := H.delete C
  obtain ⟨he,hs,hc'⟩ := reduction_tight bh w hc
  have mem : x ∈ R.trim.vertices := hs ▸ hx
  have lower : 0 < R.degree x := mem_trim_iff.mp mem
  have upper : R.degree x ≤ 3 := hc.subcubic x hx
  by_contra fail
  change ¬ (R.degree x = 2 ∨ R.degree x = 3) at fail
  have leaf : R.degree x = 1 := by omega
  have improved := HY.leaf_bound bh (H.delete_uniform C w.four) hc.subcubic hx leaf
  have order : R.vertices.card+C.card = H.vertices.card := card_sdiff_add_card_eq_card hc.within
  have hl := H.tau_delete C
  have hhard := w.hard
  have hv := w.order
  have hedge := w.size
  change R.edges.card+_=_ at he
  change 24*R.τ+4 ≤ 6*R.vertices.card+4*R.edges.card at improved
  change H.τ ≤ C.card + R.τ at hl
  omega

theorem residual_cubic_count (bh : HY.MixedBound V) {m : ℕ} {H : Hypergraph V}
    (w : Witness m H) {C : Finset V} (hc : Reduction H C) :
    ((H.delete C).vertices.filter (fun x => (H.delete C).degree x = 3)).card + 14*C.card =
      14*m+2 := by
  let R := H.delete C
  have term : ∀ x ∈ R.vertices, R.degree x = 2 + (if R.degree x = 3 then 1 else 0) := by
    intro x hx
    rcases residual_degrees bh w hc x hx with hd|hd <;> change R.degree x = _ at hd <;> simp [hd]
  have de := R.degree_sum
  have u : Uniform R.edges 4 := H.delete_uniform C w.four
  rw [sum_congr rfl term,sum_add_distrib,sum_congr rfl u] at de
  simp [← sum_filter] at de
  have order : R.vertices.card+C.card = H.vertices.card := card_sdiff_add_card_eq_card hc.within
  have he := (reduction_tight bh w hc).size
  change R.edges.card+_=_ at he
  change (R.vertices.filter (fun x => R.degree x = 3)).card + 14*C.card = 14*m+2
  have := w.order
  have := w.size
  omega

end SparseTuran.Hypergraph
