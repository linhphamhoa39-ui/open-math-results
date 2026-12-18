import Mathlib.Tactic

namespace SparseTuran.Matching

open Finset

variable {A V : Type*} [DecidableEq A] [DecidableEq V]

/-- A maximum matching of labelled pairs. Different labels may have identical
endpoints, which is needed for the degree-two vertices of a four-graph. -/
structure Maximum (L : Finset A) (ends : A → Finset V) (M : Finset A) : Prop where
  sub : M ⊆ L
  dis : M.toSet.PairwiseDisjoint ends
  best : ∀ N ⊆ L, N.toSet.PairwiseDisjoint ends → N.card ≤ M.card

omit [DecidableEq A] [DecidableEq V] in
theorem exists_maximum (L : Finset A) (ends : A → Finset V) :
    ∃ M, Maximum L ends M := by
  classical
  let candidates := L.powerset.filter (fun N => N.toSet.PairwiseDisjoint ends)
  have empty : ∅ ∈ candidates := by simp [candidates]
  obtain ⟨M,hm,best⟩ := exists_max_image candidates card ⟨_,empty⟩
  obtain ⟨hs,hd⟩ := mem_filter.mp hm
  exact ⟨M,mem_powerset.mp hs,hd,fun N sub dis =>
    best N (mem_filter.mpr ⟨mem_powerset.mpr sub,dis⟩)⟩

variable {L M : Finset A} {ends : A → Finset V}

omit [DecidableEq V] in
/-- Simultaneously remove some matching labels and insert any disjoint
replacements whose endpoints avoid every retained label. -/
theorem exchange_bound (hM : Maximum L ends M) (remove add : Finset A)
    (sub : remove ⊆ M) (allow : add ⊆ L) (ad : add.toSet.PairwiseDisjoint ends)
    (apart : Disjoint add (M \ remove))
    (across : ∀ a ∈ add, ∀ b ∈ M \ remove, Disjoint (ends a) (ends b)) :
    add.card ≤ remove.card := by
  let keep := M \ remove
  have allowed : add ∪ keep ⊆ L := union_subset allow ((sdiff_subset).trans hM.sub)
  have good : (add ∪ keep).toSet.PairwiseDisjoint ends := by
    intro a ha b hb ne
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact ad ha hb ne
    · exact across a ha b hb
    · exact (across b hb a ha).symm
    · exact hM.dis (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 ne
  have size := hM.best (add ∪ keep) allowed good
  rw [card_union_of_disjoint apart,card_sdiff sub] at size
  have h := card_le_card sub
  omega

def covered (ends : A → Finset V) (M : Finset A) := M.biUnion ends

/-- When every link has an endpoint, its support must meet a maximum matching. -/
theorem meets_covered (hM : Maximum L ends M) {a : A} (ha : a ∈ L)
    (nonempty : (ends a).Nonempty) : (ends a ∩ covered ends M).Nonempty := by
  by_contra h
  have no : ∀ x ∈ ends a, x ∉ covered ends M := fun x hx hc => h ⟨x,mem_inter.mpr ⟨hx,hc⟩⟩
  have nm : a ∉ M := by
    intro hm
    obtain ⟨x,hx⟩ := nonempty
    exact no x hx (mem_biUnion.mpr ⟨a,hm,hx⟩)
  have b := exchange_bound hM ∅ {a} (empty_subset _) (singleton_subset_iff.mpr ha)
    (by simp) (by simpa using nm) (by
      intro b hb c hc
      obtain rfl := mem_singleton.mp hb
      rw [disjoint_left]
      intro x hx hx'
      exact no x hx (mem_biUnion.mpr ⟨c,(mem_sdiff.mp hc).1,hx'⟩))
  simp at b

omit [DecidableEq V] in
/-- The two unmatched endpoints of two disjoint crossing links would allow
a one-for-two exchange at their common matching pair. -/
theorem no_two_for_one (hM : Maximum L ends M) {a b m : A}
    (hm : m ∈ M) (ha : a ∈ L) (hb : b ∈ L)
    (ne : a ≠ b) (separate : Disjoint (ends a) (ends b))
    (freshA : a ∉ M) (freshB : b ∉ M)
    (oldA : ∀ c ∈ M, c ≠ m → Disjoint (ends a) (ends c))
    (oldB : ∀ c ∈ M, c ≠ m → Disjoint (ends b) (ends c)) : False := by
  have pair : ({a,b} : Finset A).toSet.PairwiseDisjoint ends := by
    intro x hx y hy n
    simp only [coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact (n rfl).elim
    · exact separate
    · exact separate.symm
    · exact (n rfl).elim
  have h := exchange_bound hM {m} {a,b} (singleton_subset_iff.mpr hm)
    (insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩) pair (by
      rw [disjoint_left]
      intro z hz ho
      have hin := (mem_sdiff.mp ho).1
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact freshA hin
      · exact freshB hin) (by
      intro z hz c hc
      obtain ⟨hin,hn⟩ := mem_sdiff.mp hc
      have cn : c ≠ m := fun e => hn (mem_singleton.mpr e)
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact oldA c hin cn
      · exact oldB c hin cn)
  simp [ne] at h

end SparseTuran.Matching
