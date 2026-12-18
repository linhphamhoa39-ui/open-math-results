import Mathlib.Tactic

namespace SparseTuran.PackingSmall

open Finset

variable {V : Type*} [DecidableEq V]

def pencil (E : Finset (Finset V)) (q : V) : Finset (Finset V) :=
  E.filter fun e => q ∈ e

def neighbors (E : Finset (Finset V)) (q : V) : Finset V :=
  (pencil E q).biUnion fun e => e.erase q

theorem neighbor_bound (E : Finset (Finset V)) (q : V)
    (uniform : ∀ e ∈ E, e.card = 4) (degree : (pencil E q).card = 3) :
    (neighbors E q).card ≤ 9 := by
  have h := card_biUnion_le_card_mul (pencil E q) (fun e => e.erase q) 3 (by
    intro e he
    have hm := mem_filter.mp he
    rw [card_erase_of_mem hm.2, uniform e hm.1])
  simpa [neighbors, degree] using h

private theorem other_slots (a : Fin 4) :
    (univ.filter (fun u : Fin 4 × Fin 3 => u.1 ≠ a)).card = 9 := by
  revert a
  decide

/-- In a sixteen-point simple cubic four-graph a pure-core center cannot have the
adjacencies forced by exchanging each of its twelve points with the center. -/
theorem pure_core_impossible_on (Q : Finset V) (E : Finset (Finset V))
    (order : Q.card = 16) (uniform : ∀ e ∈ E, e.card = 4) (supported : ∀ e ∈ E, e ⊆ Q)
    (cubic : ∀ q ∈ Q, (pencil E q).card = 3)
    (f : Fin 4 × Fin 3 → V) (inj : Function.Injective f) (inQ : ∀ u, f u ∈ Q)
    (cross : ∀ u v : Fin 4 × Fin 3, u.1 ≠ v.1 → ∃ e ∈ E, f u ∈ e ∧ f v ∈ e) :
    False := by
  let S := univ.image f
  have size : S.card = 12 := by simp [S, card_image_of_injective _ inj]
  have closed (u : Fin 4 × Fin 3) : neighbors E (f u) ⊆ S := by
    let other := univ.filter (fun v : Fin 4 × Fin 3 => v.1 ≠ u.1)
    have sub : other.image f ⊆ neighbors E (f u) := by
      intro w hw
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
      have hrow := (mem_filter.mp hv).2
      obtain ⟨e,he,hu,hv'⟩ := cross u v (Ne.symm hrow)
      refine mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,hu⟩,mem_erase.mpr ⟨?_,hv'⟩⟩
      intro h
      exact hrow (congrArg Prod.fst (inj h))
    have sz : (other.image f).card = 9 := by
      rw [card_image_of_injective _ inj]
      exact other_slots _
    have same := eq_of_subset_of_card_le sub (by
      rw [sz]
      exact neighbor_bound E (f u) uniform (cubic _ (inQ u)))
    rw [← same]
    exact image_subset_image (subset_univ _)
  have contained : S ⊆ Q := by
    intro v hv
    obtain ⟨u,_,rfl⟩ := mem_image.mp hv
    exact inQ u
  have sc : (Q \ S).card = 4 := by rw [card_sdiff contained, size, order]
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (Q \ S).card by omega)
  have collapse (e : Finset V) (he : e ∈ pencil E w) : e = Q \ S := by
    have hm := mem_filter.mp he
    apply eq_of_subset_of_card_le _ (by rw [sc, uniform e hm.1])
    intro v hv
    apply mem_sdiff.mpr
    refine ⟨supported e hm.1 hv,?_⟩
    intro hvs
    obtain ⟨u,_,rfl⟩ := mem_image.mp hvs
    have ne : w ≠ f u := by
      rintro rfl
      exact (mem_sdiff.mp hw).2 (mem_image_of_mem f (mem_univ u))
    have hn : w ∈ neighbors E (f u) :=
      mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨hm.1,hv⟩,mem_erase.mpr ⟨ne,hm.2⟩⟩
    exact (mem_sdiff.mp hw).2 (closed u hn)
  have small : pencil E w ⊆ {Q \ S} := fun e he => mem_singleton.mpr (collapse e he)
  have h := card_le_card small
  rw [cubic w (mem_sdiff.mp hw).1,card_singleton] at h
  omega

/-- Specialization to an ambient type consisting of just the cubic core. -/
theorem pure_core_impossible [Fintype V] (E : Finset (Finset V))
    (order : Fintype.card V = 16) (uniform : ∀ e ∈ E, e.card = 4)
    (cubic : ∀ q, (pencil E q).card = 3)
    (f : Fin 4 × Fin 3 → V) (inj : Function.Injective f)
    (cross : ∀ u v : Fin 4 × Fin 3, u.1 ≠ v.1 → ∃ e ∈ E, f u ∈ e ∧ f v ∈ e) :
    False :=
  pure_core_impossible_on univ E (by simpa using order) uniform
    (fun _ _ => subset_univ _) (fun q _ => cubic q) f inj (fun _ => mem_univ _) cross

end SparseTuran.PackingSmall
