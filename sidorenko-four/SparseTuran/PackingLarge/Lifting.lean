import SparseTuran.PackingLarge.RowLabels
import SparseTuran.PackingLarge.Charts
import SparseTuran.PackingLarge.Product

namespace SparseTuran.PackingLarge

open Finset
variable {V : Type*} [DecidableEq V]

def chartEdges : List (Fin 6 ↪ V) → Family V
  | [] => ∅
  | f :: rest => chartFamily f triangleEdges ∪ chartEdges rest

def chartGround : List (Fin 6 ↪ V) → Finset V
  | [] => ∅
  | f :: rest => ambient f ∪ chartGround rest

theorem realizes_lift (rows : Fin 4 → Finset V) (parts : List (Fin 6 ↪ V)) {s : Demand}
    (h : Realizes (parts.map (project · rows)) s) :
    ∃ T : Finset V, Hits (chartEdges parts) T ∧ T.card ≤ 2 * parts.length ∧ demandFor rows T s := by
  induction parts generalizing s with
  | nil =>
    cases h
    refine ⟨∅,by simp [chartEdges,Hits],by simp,?_⟩
    intro i hi
    fin_cases i <;> contradiction
  | cons f rest ih =>
    cases h with
    | @cons _ s r _ t ht hh hr =>
      obtain ⟨T,hT,sz,hitsT⟩ := ih hr
      obtain ⟨ts,th⟩ := triTrans_sound t ht
      refine ⟨verts f t ∪ T,?_,?_,?_⟩
      · intro e he
        rcases mem_union.mp he with hf|hrest
        · obtain ⟨v,hv,ht⟩ := hit_chart th e hf
          exact ⟨v,hv,mem_union_left _ ht⟩
        · obtain ⟨v,hv,ht⟩ := hT e hrest
          exact ⟨v,hv,mem_union_right _ ht⟩
      · have st := card_verts (Or.inl rfl) f t
        rw [ts] at st
        have num : (2 : BitVec 4).toNat = 2 := rfl
        rw [num] at st
        have := card_union_le (verts f t) T
        simp only [List.length_cons]
        omega
      · intro i hsr
        simp only [BitVec.getLsbD_or,Bool.or_eq_true] at hsr
        rcases hsr with h1|h2
        · obtain ⟨v,hv,hvt⟩ := hits_project rows f t hh i h1
          exact ⟨v,hv,mem_union_left _ hvt⟩
        · obtain ⟨v,hv,hvt⟩ := hitsT i h2
          exact ⟨v,hv,mem_union_right _ hvt⟩

theorem lift_with_core (rows : Fin 4 → Finset V) (f : Fin 9 ↪ V) (parts : List (Fin 6 ↪ V))
    {t : BitVec 9} (ht : t ∈ coreTrans)
    (h : Realizes (parts.map (project · rows)) (needed t (project f rows))) :
    ∃ T : Finset V, Hits (chartFamily f coreEdges ∪ chartEdges parts) T ∧
      T.card ≤ 3 + 2 * parts.length ∧ ∀ i, ∃ v ∈ rows i, v ∈ T := by
  obtain ⟨T,hit,sz,allrows⟩ := realizes_lift rows parts h
  obtain ⟨wt,trans⟩ := coreTrans_sound t ht
  refine ⟨verts f t ∪ T,?_,?_,?_⟩
  · intro e he
    rcases mem_union.mp he with hc|hr
    · obtain ⟨v,hv,ht⟩ := hit_chart trans e hc
      exact ⟨v,hv,mem_union_left _ ht⟩
    · obtain ⟨v,hv,ht⟩ := hit e hr
      exact ⟨v,hv,mem_union_right _ ht⟩
  · have st := card_verts (Or.inr rfl) f t
    rw [wt] at st
    have num : (3 : BitVec 4).toNat = 3 := rfl
    rw [num] at st
    have := card_union_le (verts f t) T
    omega
  · intro i
    cases hbit : (needed t (project f rows)).getLsbD i with
    | false =>
      obtain ⟨v,hv,ht⟩ := (projected_meets _ _ _ _).mp hbit
      exact ⟨v,hv,mem_union_left _ ht⟩
    | true =>
      obtain ⟨v,hv,ht⟩ := allrows i hbit
      exact ⟨v,hv,mem_union_right _ ht⟩

end SparseTuran.PackingLarge
