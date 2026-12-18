import SparseTuran.HY.Components

namespace SparseTuran.HY

open Finset
variable {V : Type*} [DecidableEq V]

lemma pencil_single_of_degree_le_one {H : Hypergraph V} {u : V} {e : Finset V}
    (he : e ∈ H.edges) (ue : u ∈ e) (degree : H.degree u ≤ 1) : H.pencil u = {e} := by
  apply Eq.symm
  apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨he,ue⟩))
  simpa only [card_singleton] using degree

/-- In a transversal-critical graph a pendant two-edge is an isolated component.
Replace its leaf by its other endpoint in a witness for any putative neighboring edge. -/
theorem Critical.pendant_pair {H : Hypergraph V} (crit : Critical H) {u v : V}
    (edge : {u,v} ∈ H.edges) (deg : H.degree u ≤ 1) : H.pencil v = {{u,v}} := by
  have pen := pencil_single_of_degree_le_one edge (mem_insert_self u {v}) deg
  apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_filter.mpr ⟨edge,by simp⟩))
  intro g mg
  obtain ⟨ge,vg⟩ := mem_filter.mp mg
  by_contra ng
  have ne : g ≠ {u,v} := fun eq => ng (mem_singleton.mpr eq)
  obtain ⟨T,rest,small⟩ := crit g ge
  have nv : v ∉ T := by
    intro vt
    have hit : Hits H.edges T := by
      intro d hd
      by_cases eq : d = g
      · exact ⟨v,eq ▸ vg,vt⟩
      · exact rest d hd eq
    exact (Nat.not_le_of_lt small) (H.tau_le hit)
  have ut : u ∈ T := by
    obtain ⟨z,zp,zt⟩ := rest _ edge ne.symm
    simp only [mem_insert,mem_singleton] at zp
    rcases zp with rfl|rfl
    · exact zt
    · exact (nv zt).elim
  have hit : Hits H.edges (insert v (T.erase u)) := by
    intro d hd
    by_cases vd : v ∈ d
    · exact ⟨v,vd,mem_insert_self ..⟩
    have dg : d ≠ g := fun eq => vd (eq ▸ vg)
    obtain ⟨z,zd,zt⟩ := rest d hd dg
    have zu : z ≠ u := by
      rintro rfl
      have dp : d ∈ H.pencil z := mem_filter.mpr ⟨hd,zd⟩
      rw [pen,mem_singleton] at dp
      exact vd (by simp [dp])
    exact ⟨z,zd,mem_insert_of_mem (mem_erase.mpr ⟨zu,zt⟩)⟩
  have ub := (H.tau_le hit).trans (card_insert_le ..)
  have er := card_erase_add_one ut
  omega

/-- Early leaf exclusion for two-edges in a minimal failure of the mixed bound. -/
theorem MinimalFailure.no_two_edge_leaf {H : Hypergraph V} (h : MinimalFailure H)
    {e : Finset V} (edge : e ∈ H.edges) (size : e.card = 2) {u : V} (ue : u ∈ e) :
    2 ≤ H.degree u := by
  by_contra! low
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp size
  have pair : ∃ v, e = {u,v} := by
    rw [eq] at ue
    simp only [mem_insert,mem_singleton] at ue
    rcases ue with rfl|rfl
    · exact ⟨y,eq⟩
    · exact ⟨x,eq.trans (pair_comm ..)⟩
  obtain ⟨v,ev⟩ := pair
  have pe : H.pencil u = {e} := pencil_single_of_degree_le_one edge ue (by omega)
  have ve : H.pencil v = {e} := by
    rw [ev] at edge ⊢
    exact h.critical.pendant_pair edge (by omega)
  let B : Hypergraph V := ⟨e,{e},fun d hd => mem_singleton.mp hd ▸ Subset.rfl,
    fun d hd => mem_singleton.mp hd ▸ H.nonempty e edge⟩
  have empty : boundary H {e} = ∅ := by
    apply eq_empty_of_forall_not_mem
    intro g hg
    obtain ⟨⟨ge,ng⟩,touch⟩ := (show g ∈ H.edges ∧ g ∉ ({e} : Family V) from
      mem_sdiff.mp (mem_filter.mp hg).1), (mem_filter.mp hg).2
    obtain ⟨z,zg,zs⟩ := not_disjoint_iff.mp touch
    have ze : z ∈ e := by simpa [support] using zs
    rw [ev] at ze
    simp only [mem_insert,mem_singleton] at ze
    rcases ze with rfl|rfl
    · exact ng (pe ▸ (mem_filter.mpr ⟨ge,zg⟩ : g ∈ H.pencil z))
    · exact ng (ve ▸ (mem_filter.mpr ⟨ge,zg⟩ : g ∈ H.pencil z))
  have member : {e} ∈ blocks H 0 := mem_blocks.mpr ⟨singleton_subset_iff.mpr edge,
    ⟨B,.atom ⟨e,size,rfl,rfl⟩,rfl,by simp [B,support]⟩,by simp [empty]⟩
  simp [h.no_zero_blocks] at member

end SparseTuran.HY
