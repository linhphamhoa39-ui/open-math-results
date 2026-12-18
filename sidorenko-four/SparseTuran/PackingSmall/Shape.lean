import SparseTuran.PackingSmall.Rigidity

namespace SparseTuran.PackingSmall

open Finset

private theorem row_complete {K : Finset Slot} {i : Fin 4} (h : counts K i = 3) :
    row i ⊆ K := by
  have h₁ : (K ∩ row i).card = 3 := congrArg Fin.val h
  have h₂ : (row i).card = 3 := row_size i
  have eq := eq_of_subset_of_card_le (inter_subset_right (s₁ := K) (s₂ := row i))
    (by omega)
  rw [← eq]
  exact inter_subset_left

private theorem row_empty {K : Finset Slot} {i : Fin 4} (h : counts K i = 0) :
    Disjoint K (row i) := by
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (congrArg Fin.val h))

private theorem two_rows (f : CoreCounts) (binary : ∀ i, f i = 0 ∨ f i = 3)
    (six : total f = 6) :
    ∃ a b : Fin 4, a ≠ b ∧ ∀ i, f i = if i = a ∨ i = b then 3 else 0 := by
  have table : ∀ a b c d : Fin 4, let g : CoreCounts := ![a,b,c,d]
      (∀ i, g i = 0 ∨ g i = 3) → total g = 6 →
      ∃ u v : Fin 4, u ≠ v ∧ ∀ i, g i = if i = u ∨ i = v then 3 else 0 := by
    unfold total
    decide
  have same : f = ![f 0,f 1,f 2,f 3] := by funext i; fin_cases i <;> rfl
  exact same ▸ (table (f 0) (f 1) (f 2) (f 3) (same ▸ binary) (same ▸ six))

/-- On the literal slots, rigidity leaves an entirely triangular star, an
entirely cubic star, or exactly two full cubic rows and two full triangle rows. -/
theorem remaining_shapes {V : Type*} [DecidableEq V] (K : Finset Slot) (f : Slot → V)
    (L : Finset (Finset V)) (dis : L.toSet.PairwiseDisjoint id)
    (six : ∀ T ∈ L, T.card = 6)
    (rigid : ∀ i, (K ∩ row i).Nonempty →
      ∃ p : SlicePartition (triangleSlots K i) f, p.blocks ⊆ L) :
    K = ∅ ∨ K = univ ∨ ∃ a b : Fin 4, a ≠ b ∧ K = row a ∪ row b := by
  have h := swap_counts_of_partitions K f (fun i hi => by
    obtain ⟨p,_⟩ := rigid i hi
    exact ⟨p⟩)
  rcases classify _ h with all0|all3|all1|⟨binary,count⟩
  · left
    apply card_eq_zero.mp
    rw [← total_counts]
    simp [total,all0]
  · right; left
    apply eq_univ_of_forall
    intro u
    apply row_complete (all3 u.1)
    simp [row]
  · exact False.elim (no_one_each K f L dis six rigid all1)
  · right; right
    obtain ⟨a,b,ab,shape⟩ := two_rows _ binary count
    refine ⟨a,b,ab,?_⟩
    ext u
    by_cases hi : u.1 = a ∨ u.1 = b
    · have full := row_complete (by simpa [hi] using shape u.1)
      have hu : u ∈ K := full (by simp [row])
      simp [row,hi,hu]
    · have absent := row_empty (by simpa [hi] using shape u.1)
      have hu : u ∉ K := fun hk => disjoint_left.mp absent hk (by simp [row])
      simp [row,hi,hu]

/-- Three vertices of one of the triangle rows cannot all be parallel to a
fixed point of the other row.  Thus one admissible pair meets both rows. -/
theorem triangle_pair {V B : Type*} [DecidableEq V] [DecidableEq B]
    (C D : Finset V) (pairClass : V → B) (hc : C.Nonempty) (hd : D.card = 3)
    (double : ∀ b, (D.filter (fun y => pairClass y = b)).card ≤ 2) :
    ∃ x ∈ C, ∃ y ∈ D, pairClass x ≠ pairClass y := by
  obtain ⟨x,hx⟩ := hc
  refine ⟨x,hx,?_⟩
  by_contra! stuck
  have covered : D.filter (fun y => pairClass y = pairClass x) = D := by
    ext y
    exact ⟨fun h => (mem_filter.mp h).1,fun hy => mem_filter.mpr ⟨hy,(stuck y hy).symm⟩⟩
  have limit := double (pairClass x)
  rw [covered,hd] at limit
  omega

end SparseTuran.PackingSmall
