import SparseTuran.PackingSmall.Cubic
import SparseTuran.PackingSmall.Rows

namespace SparseTuran.PackingSmall

open Finset

variable {V : Type*} [DecidableEq V]

/-- Residual edge family when the old center is replaced by the cubic vertex
$q$. The family $F$ contains exactly the restored old-center edges omitting $q$. -/
def exchanged (R F : Finset (Finset V)) (q : V) : Finset (Finset V) :=
  (R.filter fun e => q ∉ e) ∪ F

theorem degree_after_exchange (R F : Finset (Finset V)) (q r : V)
    (separate : Disjoint R F) :
    (pencil (exchanged R F q) r).card + (pencil R r ∩ pencil R q).card =
      (pencil R r).card + (pencil F r).card := by
  have split : pencil (exchanged R F q) r =
      (pencil R r \ pencil R q) ∪ pencil F r := by
    ext e
    simp [pencil, exchanged]
    tauto
  have dis : Disjoint (pencil R r \ pencil R q) (pencil F r) := by
    rw [disjoint_left]
    intro e he hf
    exact disjoint_left.mp separate ((mem_filter.mp (mem_sdiff.mp he).1).1)
      (mem_filter.mp hf).1
  have part := card_sdiff_add_card_inter (pencil R r) (pencil R q)
  rw [split, card_union_of_disjoint dis]
  omega

/-- A retained cubic point gaining one edge has exactly one common original
edge with the exchanged point when the new residual component is cubic. -/
theorem codegree_one_of_exchange (R F : Finset (Finset V)) (q r : V)
    (separate : Disjoint R F) (old : (pencil R r).card = 3)
    (regular : (pencil (exchanged R F q) r).card = 3)
    (gain : (pencil F r).card = 1) : (pencil R r ∩ pencil R q).card = 1 := by
  have h := degree_after_exchange R F q r separate
  omega

/-- At a vertex of an untouched doubled triangle, cubicity after the exchange
requires exactly one retained restored edge. -/
theorem triangle_point_gains_one (R F : Finset (Finset V)) (q r : V)
    (separate : Disjoint R F) (old : (pencil R r).card = 2)
    (regular : (pencil (exchanged R F q) r).card = 3)
    (untouched : Disjoint (pencil R r) (pencil R q)) : (pencil F r).card = 1 := by
  have h := degree_after_exchange R F q r separate
  rw [disjoint_iff_inter_eq_empty.mp untouched, card_empty] at h
  omega

def Meets (E : Finset (Finset V)) (T : Finset V) : Prop :=
  ∀ e ∈ E, ∃ x ∈ T, x ∈ e

def deletePair (E : Finset (Finset V)) (q r : V) : Finset (Finset V) :=
  E.filter fun e => q ∉ e ∧ r ∉ e

theorem five_edges_deleted (E : Finset (Finset V)) (q r : V)
    (dq : (pencil E q).card = 3) (dr : (pencil E r).card = 3)
    (co : (pencil E q ∩ pencil E r).card = 1) :
    E.card = (deletePair E q r).card + 5 := by
  have both := card_union_add_card_inter (pencil E q) (pencil E r)
  have sub : pencil E q ∪ pencil E r ⊆ E := by
    intro e he
    rcases mem_union.mp he with h|h <;> exact (mem_filter.mp h).1
  have rem : deletePair E q r = E \ (pencil E q ∪ pencil E r) := by
    ext e
    simp [deletePair,pencil]
    tauto
  rw [rem, card_sdiff sub]
  have bound := card_le_card sub
  omega

/-- Two compatible core points can be forced into a size-optimal transversal
by applying the subcubic inequality on their common deletion. -/
theorem compatible_pair (E : Finset (Finset V)) (q r : V) {n t : ℕ}
    (order : 2 ≤ n) (tight : 12*t = 3*n + 2*E.card)
    (dq : (pencil E q).card = 3) (dr : (pencil E r).card = 3)
    (co : (pencil E q ∩ pencil E r).card = 1)
    (hy : ∃ T, Meets (deletePair E q r) T ∧
      12 * T.card ≤ 3*(n-2) + 2*(deletePair E q r).card) :
    ∃ U, Meets E U ∧ U.card ≤ t ∧ q ∈ U ∧ r ∈ U := by
  obtain ⟨T,hT,hc⟩ := hy
  have hdrop := pair_drop tight (show n = (n-2) + 2 by omega)
    (five_edges_deleted E q r dq dr co) hc
  refine ⟨insert q (insert r T),?_,?_,by simp,by simp⟩
  · intro e he
    by_cases hq : q ∈ e
    · exact ⟨q,by simp,hq⟩
    by_cases hr : r ∈ e
    · exact ⟨r,by simp,hr⟩
    obtain ⟨x,hx,hxe⟩ := hT e (mem_filter.mpr ⟨he,hq,hr⟩)
    exact ⟨x,by simp [hx],hxe⟩
  · have hq := card_insert_le q (insert r T)
    have hr := card_insert_le r T
    omega

/-- Adjoining independently chosen component transversals hits the component
edges as well as two pure-core and two pure-triangle triples. -/
theorem glue_pair (Q D : Finset (Finset V)) (U T A B C D' : Finset V)
    (qcore : Meets Q U) (tri : Meets D T)
    (hitA : ∃ x ∈ U, x ∈ A) (hitB : ∃ x ∈ U, x ∈ B)
    (hitC : ∃ x ∈ T, x ∈ C) (hitD : ∃ x ∈ T, x ∈ D') :
    Meets (Q ∪ D ∪ {A,B,C,D'}) (U ∪ T) ∧ (U ∪ T).card ≤ U.card + T.card := by
  refine ⟨?_,card_union_le _ _⟩
  intro e he
  rcases mem_union.mp he with hold|hrow
  · rcases mem_union.mp hold with h|h
    · obtain ⟨x,hx,he⟩ := qcore e h
      exact ⟨x,mem_union_left _ hx,he⟩
    · obtain ⟨x,hx,he⟩ := tri e h
      exact ⟨x,mem_union_right _ hx,he⟩
  · simp only [mem_insert,mem_singleton] at hrow
    rcases hrow with rfl|rfl|rfl|rfl
    · exact hitA.imp (fun _ h => ⟨mem_union_left _ h.1,h.2⟩)
    · exact hitB.imp (fun _ h => ⟨mem_union_left _ h.1,h.2⟩)
    · exact hitC.imp (fun _ h => ⟨mem_union_right _ h.1,h.2⟩)
    · exact hitD.imp (fun _ h => ⟨mem_union_right _ h.1,h.2⟩)

end SparseTuran.PackingSmall
