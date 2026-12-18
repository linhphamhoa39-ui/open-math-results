import SparseTuran.HY.Contraction

namespace SparseTuran.HY

open Finset
variable {V : Type*} [DecidableEq V]

theorem MinimalFailure.two_boundary {H R : Hypergraph V} (m : MinimalFailure H)
    (bad : Bad R) (sub : R.edges ⊆ H.edges) : 2 ≤ (boundary H R.edges).card := by
  by_contra! low
  let i := (boundary H R.edges).card
  have mem : R.edges ∈ blocks H i :=
    mem_blocks.mpr ⟨sub,⟨R,bad,rfl,bad.full_support⟩,rfl⟩
  have cases : i = 0 ∨ i = 1 := by dsimp [i]; omega
  rcases cases with eq|eq
  · simp [eq,m.no_zero_blocks] at mem
  · simp [eq,m.no_one_blocks] at mem

namespace PairAttachment
variable {H B R : Hypergraph V} {a : Finset V} (h : PairAttachment H B a)

private theorem same_points (bad : Bad R) (sub : R.edges ⊆ h.contract.edges) :
    R.vertices ∩ B.vertices ⊆ a := by
  have rv : R.vertices ⊆ h.contract.vertices := bad.full_support ▸ support_within sub
  rw [← h.intersection]
  exact Finset.inter_subset_inter rv (Subset.refl B.vertices)

private theorem outer {g : Finset V} {F : Family V} (hg : g ∈ boundary H F) :
    g ∈ H.edges ∧ g ∉ F ∧ ∃ z, z ∈ g ∧ z ∈ support F := by
  obtain ⟨hm,t⟩ := mem_filter.mp hg
  obtain ⟨he,n⟩ := mem_sdiff.mp hm
  exact ⟨he,n,not_disjoint_iff.mp t⟩

private theorem outer_of {G : Hypergraph V} {g : Finset V} {F : Family V}
    (he : g ∈ G.edges) (n : g ∉ F) {z : V} (zg : z ∈ g) (zF : z ∈ support F) :
    g ∈ boundary G F := mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,n⟩,not_disjoint_iff.mpr ⟨z,zg,zF⟩⟩

/-- Small-boundary blocks containing the new edge expand to small-boundary
blocks of the original graph. -/
private theorem containing (m : MinimalFailure H) (bad : Bad R) (sub : R.edges ⊆ h.contract.edges)
    (mem : a ∈ R.edges) : 2 ≤ (boundary h.contract R.edges).card := by
  obtain ⟨L,root,mark⟩ := h.rooted
  let G := graft R B a
  have good : Bad G := root.graft_bad R bad a mem mark (h.same_points bad sub)
  have inside : G.edges ⊆ H.edges := by
    intro g hg
    rcases mem_union.mp hg with r|b
    · rcases mem_insert.mp (sub (mem_of_mem_erase r)) with eq|out
      · exact ((mem_erase.mp r).1 eq).elim
      · exact (mem_sdiff.mp out).1
    · exact h.sub b
  apply le_trans (m.two_boundary good inside)
  apply card_le_card
  intro g hg
  obtain ⟨he,ng,z,zg,zold⟩ := outer hg
  have ne : g ∉ B.edges := fun b => ng (mem_union_right _ b)
  have extg := mem_sdiff.mpr ⟨he,ne⟩
  have gr : g ∉ R.edges := by
    intro ig
    by_cases ga : g = a
    · exact h.absent (ga ▸ extg)
    · exact ng (mem_union_left _ (mem_erase.mpr ⟨ga,ig⟩))
  have zv : z ∈ G.vertices := good.full_support ▸ zold
  have zr : z ∈ R.vertices := by
    rcases mem_union.mp zv with r|b
    · exact r
    · exact R.contained _ mem (h.meet _ extg (mem_inter.mpr ⟨zg,b⟩))
  exact outer_of (mem_insert_of_mem extg) gr zg (bad.full_support ▸ zr)

/-- If a block misses the new edge, touching one of its ports makes that point
meet every original boundary edge. Minimal transversals through the point
then violate the original graph's edge criticality. -/
private theorem avoiding (m : MinimalFailure H) (bad : Bad R) (sub : R.edges ⊆ h.contract.edges)
    (abs : a ∉ R.edges) : 2 ≤ (boundary h.contract R.edges).card := by
  have old : R.edges ⊆ H.edges := by
    intro e he
    rcases mem_insert.mp (sub he) with eq|out
    · exact (abs (eq ▸ he)).elim
    · exact (mem_sdiff.mp out).1
  have lower := m.two_boundary bad old
  have meet := h.same_points bad sub
  by_cases dis : Disjoint a R.vertices
  · apply le_trans lower
    apply card_le_card
    intro g hg
    obtain ⟨he,ng,z,zg,zr⟩ := outer hg
    have rv : z ∈ R.vertices := bad.full_support ▸ zr
    have notb : g ∉ B.edges := fun b =>
      disjoint_left.mp dis (meet (mem_inter.mpr ⟨rv,B.contained _ b zg⟩)) rv
    exact outer_of (mem_insert_of_mem (mem_sdiff.mpr ⟨he,notb⟩)) ng zg zr
  · obtain ⟨s,sa,sr⟩ := not_disjoint_iff.mp dis
    have port : a ∈ boundary h.contract R.edges :=
      outer_of (mem_insert_self ..) abs sa (bad.full_support ▸ sr)
    by_contra! small
    have only : boundary h.contract R.edges = {a} := Eq.symm
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr port) (by simp; omega))
    obtain ⟨L,root,mark⟩ := h.rooted
    obtain ⟨T,ht,tc,st⟩ := bad.fits_single sr
    apply m.critical.obstructs_boundary old bad.full_support (card_pos.mp (by omega)) ht tc
    intro g hg
    obtain ⟨he,ng,z,zg,zr⟩ := outer hg
    have rv : z ∈ R.vertices := bad.full_support ▸ zr
    have bg : g ∈ B.edges := by
      by_contra nb
      have out := mem_sdiff.mpr ⟨he,nb⟩
      have gk : g ∈ boundary h.contract R.edges :=
        outer_of (mem_insert_of_mem out) ng zg zr
      rw [only,mem_singleton] at gk
      exact h.absent (gk ▸ out)
    have za := meet (mem_inter.mpr ⟨rv,B.contained _ bg zg⟩)
    rcases root.twins mark g bg with sep|all
    · exact (disjoint_left.mp sep za zg).elim
    · exact ⟨s,all sa,st (mem_singleton_self _)⟩

theorem no_small_blocks (m : MinimalFailure H) {i : ℕ} (small : i ≤ 1) :
    blocks h.contract i = ∅ := by
  apply eq_empty_of_forall_not_mem
  intro F hF
  obtain ⟨sub,⟨R,bad,rfl,_⟩,cnt⟩ := mem_blocks.mp hF
  by_cases mark : a ∈ R.edges
  · have lo := h.containing m bad sub mark; omega
  · have lo := h.avoiding m bad sub mark; omega

theorem uncorrected (m : MinimalFailure H) : phi h.contract = weight h.contract := by
  have h0 := h.no_small_blocks m (i:=0) (by decide)
  have h1 := h.no_small_blocks m (i:=1) (by decide)
  have cone : b1 h.contract = 0 := by
    apply Nat.le_zero.mp
    apply Finset.sup_le
    intro M hm
    have sub := (mem_packings.mp hm).1
    simp [h1] at sub
    simp [sub]
  simp [phi,b0,h0,cone]

end PairAttachment
end SparseTuran.HY
