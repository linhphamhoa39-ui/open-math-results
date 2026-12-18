import SparseTuran.PackingLarge.CoreFamily
import SparseTuran.PackingLarge.ResidualFacts
import SparseTuran.Reduction.Capacity

namespace SparseTuran.PackingLarge

open Finset Hypergraph Matching LargeStructure
variable {V : Type*} [DecidableEq V]

/-- A minimum-parameter counterexample cannot have a maximum packing of
size m. The two local outcomes give a global cover or a detachable triangle. -/
theorem eliminate (bh : HY.MixedBound V) {m : ℕ} {H : Hypergraph V} (w : Minimal m H)
    {C : Finset V} (max : Maximum H C) (card : C.card = m) : False := by
  classical
  let R := H.delete C
  have red := max.reduction bh w.toWitness
  have rt := residual_tau bh w.toWitness red
  have es := (reduction_tight bh w.toWitness red).size
  have nv := card_sdiff_add_card_eq_card red.within
  have order := w.order
  have size := w.size
  change R.vertices.card + C.card = H.vertices.card at nv
  change R.edges.card + 4*C.card = H.edges.card at es
  change R.τ + C.card = 3*m+1 at rt
  have n : R.vertices.card = 6*m+3 := by omega
  have e : R.edges.card = 3*m+2 := by omega
  have tau : R.τ = 2*m+1 := by omega
  have min2 (v : V) (hv : v ∈ R.vertices) : 2 ≤ R.degree v := by
    rcases residual_degrees bh w.toWitness red v hv with h|h <;> change R.degree v = _ at h <;> omega
  have cubic := residual_cubic_count bh w.toWitness red
  change (R.vertices.filter (fun x => R.degree x = 3)).card + 14*C.card = 14*m+2 at cubic
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < (R.vertices.filter (fun x => R.degree x = 3)).card)
  obtain ⟨pR,p3⟩ := mem_filter.mp hp
  obtain ⟨k,_⟩ := structure_at R m (H.delete_uniform C w.four) n e tau.ge min2 p pR p3
  have pos := w.positive
  obtain ⟨s,hs⟩ := card_pos.mp (by omega : 0 < C.card)
  have cap2 (v) (hv : v ∈ R.vertices) : ((H.rows s).filter (v ∈ ·)).card ≤ 2 := by
    have lower := min2 v hv
    have upper := degree_le_four bh w.toWitness (mem_sdiff.mp hv).1
    have c := max.1.capacity hs v
    change R.degree v + _ ≤ _ at c
    omega
  have cap1 (i : Fin 9) (hi : (3 : BitVec 9).getLsbD i = true) :
      ((H.rows s).filter (k.label i ∈ ·)).card ≤ 1 := by
    have lower := special_degree k i hi
    have upper := degree_le_four bh w.toWitness (mem_sdiff.mp (core_label_within k i)).1
    have c := max.1.capacity hs (k.label i)
    change R.degree (k.label i) + _ ≤ _ at c
    omega
  rcases core_family_alternative k (H.rows s) ((H.rows_card s).trans (max.1.four s hs))
    (row_uniform w.four s) (fun _ h => max.1.row_within hs h) cap2 cap1 with solution|triangle
  · obtain ⟨T,hit,star,bound⟩ := solution
    exact blocked bh w.toWitness max hs hit (tau.symm ▸ bound) star
  · obtain ⟨D,hD,allrows⟩ := triangle
    exact w.no_full_triangle bh max.1 hs (component_isolated k hD)
      (model_triangle (k.models _ hD).1 (k.models _ hD).2) allrows

end SparseTuran.PackingLarge
