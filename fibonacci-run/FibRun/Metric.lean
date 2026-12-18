import FibRun.Words
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.SimpleGraph.Metric

open Finset

namespace FibRun

abbrev Vertex (L : ℕ) := {S : Word // Good L S}

def ham (S T : Word) : ℕ := (S \ T).card + (T \ S).card

theorem ham_self (S : Word) : ham S S = 0 := by simp [ham]

theorem ham_comm (S T : Word) : ham S T = ham T S := Nat.add_comm ..

private theorem diff_triangle (S T U : Word) :
    (S \ U).card ≤ (S \ T).card + (T \ U).card := by
  calc
    _ ≤ ((S \ T) ∪ (T \ U)).card := by
      apply card_le_card
      intro i hi
      obtain ⟨hs,hu⟩ := mem_sdiff.mp hi
      by_cases ht : i ∈ T
      · exact mem_union_right _ (mem_sdiff.mpr ⟨ht,hu⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hs,ht⟩)
    _ ≤ _ := card_union_le ..

theorem ham_triangle (S T U : Word) : ham S U ≤ ham S T + ham T U := by
  have := diff_triangle S T U
  have := diff_triangle U T S
  unfold ham
  omega

theorem ham_card (S T : Word) : ham S T + 2*(S ∩ T).card = S.card + T.card := by
  have h := card_sdiff_add_card_inter S T
  have h' := card_sdiff_add_card_inter T S
  rw [inter_comm T S] at h'
  unfold ham
  omega

theorem ham_erase {S : Word} {z : ℕ} (hz : z ∈ S) : ham S (S.erase z) = 1 := by
  have hi : S ∩ S.erase z = S.erase z := inter_eq_right.mpr (erase_subset ..)
  have := ham_card S (S.erase z)
  rw [hi] at this
  have hc := card_erase_add_one hz
  omega

def graph (L : ℕ) : SimpleGraph (Vertex L) where
  Adj S T := ham S.1 T.1 = 1
  symm S T h := (ham_comm _ _).trans h
  loopless S := by simp [ham_self]

private theorem erase_outside {S T : Word} (hsub : T ⊆ S) (hcard : T.card ≤ 1) (hne : S ≠ T) :
    ∃ z ∈ S, z ∉ T ∧ ((∀ i, i+1=z → i ∉ S) ∨ z+1 ∉ S) := by
  have hS : S.Nonempty := by
    by_contra h
    have h0 : S = ∅ := not_nonempty_iff_eq_empty.mp h
    exact hne (Subset.antisymm (h0 ▸ empty_subset _) hsub)
  by_cases ht : S.min' hS ∈ T
  · refine ⟨S.max' hS, S.max'_mem hS, ?_, Or.inr ?_⟩
    · intro hx
      have he := card_le_one.mp hcard _ ht _ hx
      apply hne
      apply Subset.antisymm _ hsub
      intro i hi
      have h1 := S.min'_le i hi
      have h2 := S.le_max' i hi
      have heq : i=S.min' hS := by omega
      rwa [heq]
    · intro hx
      have := S.le_max' _ hx
      omega
  · refine ⟨S.min' hS, S.min'_mem hS, ht, Or.inl ?_⟩
    intro i he hi
    have := S.min'_le i hi
    omega

private theorem shrink {L : ℕ} (S : Vertex L) (T : Word) (hsub : T ⊆ S.1) (hcard : T.card ≤ 1) :
    ∃ U : Vertex L, U.1 = T ∧ ∃ w : (graph L).Walk S U, w.length + T.card = S.1.card := by
  by_cases he : S.1=T
  · exact ⟨S, he, .nil, by simp [he]⟩
  obtain ⟨z, hz, hzt, hend⟩ := erase_outside hsub hcard he
  let S' : Vertex L := ⟨S.1.erase z, good_erase S.2 hz hend⟩
  have hsub' : T ⊆ S'.1 := by
    intro i hi
    exact mem_erase.mpr ⟨fun heq => hzt (heq ▸ hi), hsub hi⟩
  have hc : S'.1.card + 1 = S.1.card := card_erase_add_one hz
  obtain ⟨U, hU, w, hw⟩ := shrink S' T hsub' hcard
  refine ⟨U, hU, .cons (show (graph L).Adj S S' from ham_erase hz) w, ?_⟩
  rw [SimpleGraph.Walk.length_cons]
  omega
termination_by S.1.card
decreasing_by exact card_erase_lt_of_mem hz

/-- A common empty or singleton support can be retained while trimming both words. -/
theorem common_upper {L : ℕ} (S T : Vertex L) (A : Word)
    (hs : A ⊆ S.1) (ht : A ⊆ T.1) (hA : A.card ≤ 1) :
    (graph L).Reachable S T ∧ (graph L).dist S T + 2*A.card ≤ S.1.card+T.1.card := by
  obtain ⟨U, hU, u, hu⟩ := shrink S A hs hA
  obtain ⟨V, hV, v, hv⟩ := shrink T A ht hA
  have hEq : V = U := Subtype.ext (hV.trans hU.symm)
  subst V
  let w := u.append v.reverse
  refine ⟨⟨w⟩, ?_⟩
  have hd := SimpleGraph.dist_le w
  have hw : w.length = u.length + v.length := by simp [w]
  omega

private theorem ham_le_walk {L : ℕ} {S T : Vertex L} (w : (graph L).Walk S T) :
    ham S.1 T.1 ≤ w.length := by
  induction w with
  | nil => simp [ham_self]
  | @cons v x y h w ih =>
    have h' : ham v.1 x.1 = 1 := h
    have ht := ham_triangle v.1 x.1 y.1
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem ham_le_dist {L : ℕ} (S T : Vertex L) : ham S.1 T.1 ≤ (graph L).dist S T := by
  obtain ⟨hr, _⟩ := common_upper S T ∅ (empty_subset _) (empty_subset _) (by simp)
  obtain ⟨w,hw⟩ := hr.exists_walk_length_eq_dist
  rw [← hw]
  exact ham_le_walk w

end FibRun
