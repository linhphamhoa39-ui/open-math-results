import SparseTuran.PackingSmall.Rows

namespace SparseTuran.PackingSmall

open Finset

abbrev Slot := Fin 4 × Fin 3

def row (i : Fin 4) : Finset Slot := univ.filter fun u => u.1 = i

theorem row_size (i : Fin 4) : (row i).card = 3 := by
  revert i
  decide

def counts (K : Finset Slot) : CoreCounts := fun i =>
  ⟨(K ∩ row i).card, by
    have h := card_le_card (inter_subset_right (s₁ := K) (s₂ := row i))
    rw [row_size] at h
    omega⟩

theorem total_counts (K : Finset Slot) : total (counts K) = K.card := by
  have fibre (i : Fin 4) : K.filter (fun u => u.1 = i) = K ∩ row i := by
    ext x
    simp [row]
  have h := sum_card_fiberwise_eq_card_filter K (univ : Finset (Fin 4)) Prod.fst
  simpa [fibre, Fin.sum_univ_four, total, counts] using h

def triangleSlots (K : Finset Slot) (i : Fin 4) : Finset Slot := (row i)ᶜ \ K

theorem slot_balance (K : Finset Slot) (i : Fin 4) :
    total (counts K) + (triangleSlots K i).card = ((counts K) i).val + 9 := by
  rw [total_counts]
  have h₁ := card_sdiff_add_card_inter K (row i)
  have h₂ := card_sdiff_add_card_inter (row i)ᶜ K
  have hi : (row i)ᶜ ∩ K = K \ row i := by
    ext u
    simp [and_comm]
  rw [hi, card_compl, row_size] at h₂
  have size : Fintype.card Slot = 12 := by decide
  rw [size] at h₂
  change K.card + ((row i)ᶜ \ K).card = (K ∩ row i).card + 9
  omega

/-- After an exchange, each retained doubled triangle is present in full, with
exactly one occurrence of each vertex.  The cardinal proof permits any number of
pairwise disjoint blocks before applying the nine-slot upper bound. -/
structure SlicePartition {V : Type*} [DecidableEq V]
    (P : Finset Slot) (f : Slot → V) where
  blocks : Finset (Finset V)
  six : ∀ T ∈ blocks, T.card = 6
  disjoint : blocks.toSet.PairwiseDisjoint id
  covered : P.image f = blocks.biUnion id
  unique : Set.InjOn f P

theorem slice_card {V : Type*} [DecidableEq V] {P : Finset Slot} {f : Slot → V}
    (s : SlicePartition P f) : P.card = s.blocks.card * 6 := by
  calc
    P.card = (P.image f).card := (card_image_of_injOn s.unique).symm
    _ = (s.blocks.biUnion id).card := congrArg card s.covered
    _ = ∑ b ∈ s.blocks, b.card := card_biUnion s.disjoint
    _ = s.blocks.card * 6 := sum_const_nat s.six

/-- Connect the actual four-by-three incidence grid with the finite row
classification. A cubic-containing row can be exchanged at one of its points. -/
theorem swap_counts_of_partitions {V : Type*} [DecidableEq V] (K : Finset Slot)
    (f : Slot → V)
    (rigid : ∀ i, (K ∩ row i).Nonempty → Nonempty (SlicePartition (triangleSlots K i) f)) :
    SwapCounts (counts K) := by
  intro i pos
  have hp : (K ∩ row i).Nonempty := card_pos.mp pos
  obtain ⟨p⟩ := rigid i hp
  have six := slice_card p
  have bal := slot_balance K i
  have nine : (triangleSlots K i).card ≤ 9 := by
    have h := card_le_card (sdiff_subset (s := (row i)ᶜ) (t := K))
    simpa [card_compl, row_size, triangleSlots] using h
  omega

private theorem unique_block {V : Type*} [DecidableEq V] {P : Finset Slot}
    {f : Slot → V} (p : SlicePartition P f) (six : P.card = 6) :
    ∃ T ∈ p.blocks, P.image f = T := by
  have h := slice_card p
  obtain ⟨T,hT⟩ := card_eq_one.mp (show p.blocks.card = 1 by omega)
  refine ⟨T,by simp [hT],?_⟩
  simpa [hT] using p.covered

/-- The common original component partition rules out four rows of the form
one cubic and two triangle points, directly on the unpermuted twelve slots. -/
theorem no_one_each {V : Type*} [DecidableEq V] (K : Finset Slot) (f : Slot → V)
    (L : Finset (Finset V)) (dis : L.toSet.PairwiseDisjoint id)
    (six : ∀ T ∈ L, T.card = 6)
    (rigid : ∀ i, (K ∩ row i).Nonempty →
      ∃ p : SlicePartition (triangleSlots K i) f, p.blocks ⊆ L)
    (ones : ∀ i, counts K i = 1) : False := by
  have total₁ : total (counts K) = 4 := by simp [total,ones]
  have kfour : K.card = 4 := (total_counts K).symm.trans total₁
  have outside : Kᶜ.card = 8 := by rw [card_compl,kfour]; decide
  have joint (u v : Slot) (hu : u ∈ Kᶜ) (hv : v ∈ Kᶜ) :
      (∃ T ∈ L, f u ∈ T ∧ f v ∈ T) ∧ (f u = f v → u = v) := by
    have rows : ∀ a b : Fin 4, ∃ i : Fin 4, a ≠ i ∧ b ≠ i := by decide
    obtain ⟨i,hi,hj⟩ := rows u.1 v.1
    have pos : 0 < (counts K i).val := by simp [ones]
    obtain ⟨p,sub⟩ := rigid i (card_pos.mp pos)
    have bal := slot_balance K i
    rw [total₁,ones] at bal
    obtain ⟨T,hT,whole⟩ := unique_block p (by omega)
    have uP : u ∈ triangleSlots K i := by simpa [triangleSlots,row,hi] using mem_compl.mp hu
    have vP : v ∈ triangleSlots K i := by simpa [triangleSlots,row,hj] using mem_compl.mp hv
    refine ⟨⟨T,sub hT,whole ▸ mem_image_of_mem f uP,whole ▸ mem_image_of_mem f vP⟩,?_⟩
    exact p.unique uP vP
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < Kᶜ.card by omega)
  obtain ⟨T,hT,huT,_⟩ := (joint u u hu hu).1
  have sub : Kᶜ.image f ⊆ T := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨B,hB,hub,hvb⟩ := (joint u v hu hv).1
    by_cases same : B = T
    · simpa [same] using hvb
    exact False.elim (disjoint_left.mp (dis hB hT same) hub huT)
  have inj : Set.InjOn f (Kᶜ : Finset Slot) := fun u hu v hv => (joint u v hu hv).2
  have bound := card_le_card sub
  rw [card_image_of_injOn inj,outside,six T hT] at bound
  omega

end SparseTuran.PackingSmall
