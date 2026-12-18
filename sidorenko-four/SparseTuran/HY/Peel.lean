import SparseTuran.HY.BlockSplit

namespace SparseTuran.HY
open Finset
variable {V : Type*} [DecidableEq V]

/-- The optimum of a graph dominates the sum of the optima on two disjoint
vertex sets, using only the edges completely contained in the sets. -/
theorem block_lower {K R : Hypergraph V} (old : R.edges ⊆ K.edges) :
    R.τ + (K.delete R.vertices).τ ≤ K.τ := by
  obtain ⟨T,_,ht,tc⟩ := K.optimal
  have left : Hits R.edges (T ∩ R.vertices) := by
    intro d hd; obtain ⟨z,zd,zt⟩ := ht _ (old hd)
    exact ⟨z,zd,mem_inter.mpr ⟨zt,R.contained _ hd zd⟩⟩
  have right : Hits (K.delete R.vertices).edges (T \ R.vertices) := by
    intro d hd; obtain ⟨dm,dis⟩ := mem_filter.mp hd
    obtain ⟨z,zd,zt⟩ := ht _ dm
    exact ⟨z,zd,mem_sdiff.mpr ⟨zt,disjoint_left.mp dis zd⟩⟩
  have lb := R.tau_le left
  have rb := (K.delete R.vertices).tau_le right
  have sum := card_sdiff_add_card_inter T R.vertices
  omega

/-- A block with a single outside edge can be peeled when that edge is hit
by either part of the chosen transversals. -/
theorem peel_hits {K R : Hypergraph V} (bad : Bad R) {g : Finset V}
    (bd : boundary K R.edges={g}) {T S : Finset V}
    (hs : Hits R.edges S) (ht : Hits (K.delete R.vertices).edges T)
    (link : ∃ z∈g, z∈S∪T) : Hits K.edges (S∪T) := by
  intro d dh
  by_cases dr : d∈R.edges
  · obtain ⟨z,zd,zs⟩ := hs _ dr
    exact ⟨z,zd,mem_union_left _ zs⟩
  by_cases dg : d=g
  · exact dg ▸ link
  have dis : Disjoint d R.vertices := by
    by_contra meet
    have atEdge : d ∈ boundary K R.edges := mem_filter.mpr ⟨mem_sdiff.mpr ⟨dh,dr⟩,bad.full_support ▸ meet⟩
    exact dg (mem_singleton.mp (bd ▸ atEdge))
  obtain ⟨z,zd,zt⟩ := ht _ (mem_filter.mpr ⟨dh,dis⟩)
  exact ⟨z,zd,mem_union_right _ zt⟩

theorem peel_tau {K R : Hypergraph V} (bad : Bad R) {g : Finset V}
    (bd : boundary K R.edges={g}) : K.τ ≤ R.τ + (K.delete R.vertices).τ := by
  obtain ⟨T,_,ht,tc⟩ := (K.delete R.vertices).optimal
  have gm : g ∈ boundary K R.edges := bd ▸ mem_singleton_self _
  obtain ⟨x,xg,xr⟩ := not_disjoint_iff.mp (mem_filter.mp gm).2
  obtain ⟨S,hs,sc,xs⟩ := bad.fits_single (bad.full_support ▸ xr : x∈R.vertices)
  have all := peel_hits bad bd hs ht ⟨x,xg,mem_union_left _ (xs (mem_singleton_self _))⟩
  exact (K.tau_le all).trans ((card_union_le ..).trans (Nat.add_le_add sc tc.le))

theorem peel_weight {K R : Hypergraph V} (bad : Bad R) (old : R.edges ⊆ K.edges) {g : Finset V}
    (bd : boundary K R.edges={g}) : weight K = weight R + weight (K.delete R.vertices) + edgeWeight g.card := by
  have s := split_off_block bad old
  have eq := s.edges
  change K.edges \ boundary K R.edges = R.edges ∪ (K.delete R.vertices).edges at eq
  rw [bd,sdiff_singleton_eq_erase] at eq
  have gm : g ∈ K.edges := (mem_sdiff.mp (mem_filter.mp (bd ▸ mem_singleton_self _ : g∈boundary K R.edges)).1).1
  have vc := card_union_of_disjoint s.apart
  rw [← s.vertices] at vc
  change K.vertices.card = _ at vc
  have dis : Disjoint R.edges (K.delete R.vertices).edges := by
    apply disjoint_left.mpr
    intro d dr dk
    obtain ⟨z,zd⟩ := R.nonempty _ dr
    exact disjoint_left.mp (mem_filter.mp dk).2 zd (R.contained _ dr zd)
  have costs := sum_erase_add K.edges (fun d => edgeWeight d.card) gm
  dsimp only at costs
  rw [eq,sum_union dis] at costs
  unfold weight; omega

/-- Among deleted host edges only one designated edge may touch a surviving
point outside the avoided set. Every optimum of the surviving graph avoids
that set. -/
structure AvoidingCore (H K : Hypergraph V) (X c : Finset V) : Prop where
  sub : K.edges ⊆ H.edges
  missing : ∀ d∈H.edges, d∉K.edges → d≠c → d ∩ K.vertices ⊆ X
  avoid : ∀ T : Finset V, Hits K.edges T → T.card≤K.τ → Disjoint T X

namespace AvoidingCore
variable {H K R : Hypergraph V} {X c : Finset V} (core : AvoidingCore H K X c)
include core

theorem touch (m : MinimalFailure H) (bad : Bad R) (inside : R.edges ⊆ K.edges)
    (small : (boundary K R.edges).card ≤ 1) : ¬ Disjoint R.vertices X := by
  intro no
  have cap := m.three_boundary bad (inside.trans core.sub)
  have pts : R.vertices ⊆ K.vertices := bad.full_support ▸ support_within inside
  have bound : boundary H R.edges ⊆ insert c (boundary K R.edges) := by
    intro d dh
    by_cases dc : d=c
    · simp [dc]
    obtain ⟨dm,nt⟩ := mem_filter.mp dh
    obtain ⟨hd,nr⟩ := mem_sdiff.mp dm
    by_cases dk : d∈K.edges
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_sdiff.mpr ⟨dk,nr⟩,nt⟩)
    obtain ⟨z,zd,zr⟩ := not_disjoint_iff.mp nt
    have rv : z∈R.vertices := bad.full_support ▸ zr
    exact (disjoint_left.mp no rv (core.missing d hd dk dc (mem_inter.mpr ⟨zd,pts rv⟩))).elim
  have ub := (card_le_card bound).trans (card_insert_le ..)
  omega

theorem not_closed (m : MinimalFailure H) (bad : Bad R) (inside : R.edges ⊆ K.edges) :
    (boundary K R.edges).Nonempty := by
  by_contra no
  have empty := not_nonempty_iff_eq_empty.mp no
  obtain ⟨x,xr,xx⟩ := not_disjoint_iff.mp (core.touch m bad inside (by simp [empty]))
  obtain ⟨S,hs,sc,xs⟩ := bad.fits_single xr
  have boundaryHit : Hits (boundary K R.edges) S := by rw [empty]; intro d hd; simp at hd
  obtain ⟨T,ht,tc,st⟩ := fits_of_local bad inside hs sc boundaryHit
  exact disjoint_left.mp (core.avoid T ht tc) (st (xs (mem_singleton_self _))) xx

/-- Peeling one one-boundary block enlarges the set avoided by every minimum
transversal by its unique boundary edge. -/
theorem peel (m : MinimalFailure H) (bad : Bad R) (inside : R.edges ⊆ K.edges) {g : Finset V}
    (bd : boundary K R.edges={g}) : AvoidingCore H (K.delete R.vertices) (X∪g) c := by
  obtain ⟨x,xr,xx⟩ := not_disjoint_iff.mp (core.touch m bad inside (by simp [bd]))
  constructor
  · exact (filter_subset ..).trans core.sub
  · intro d dh notSurvive dc z hz
    obtain ⟨zd,zk⟩ := mem_inter.mp hz
    obtain ⟨vk,outR⟩ := mem_sdiff.mp zk
    by_cases dk : d∈K.edges
    · have nr : d∉R.edges := fun inc => outR (R.contained _ inc zd)
      have touch : ¬Disjoint d R.vertices := fun dis => notSurvive (mem_filter.mpr ⟨dk,dis⟩)
      have border : d∈boundary K R.edges := mem_filter.mpr ⟨mem_sdiff.mpr ⟨dk,nr⟩,bad.full_support ▸ touch⟩
      exact mem_union_right _ ((mem_singleton.mp (bd ▸ border)) ▸ zd)
    · exact mem_union_left _ (core.missing d dh dk dc (mem_inter.mpr ⟨zd,vk⟩))
  · intro T ht tc
    have lift {S : Finset V} (hs : Hits R.edges S) (sc : S.card≤R.τ) (link : ∃ z∈g, z∈S∪T) :
        Disjoint (S∪T) X := core.avoid _ (peel_hits bad bd hs ht link)
      ((card_union_le ..).trans ((Nat.add_le_add sc tc).trans (block_lower inside)))
    have gm : g ∈ boundary K R.edges := bd ▸ mem_singleton_self _
    obtain ⟨z,zg,zr⟩ := not_disjoint_iff.mp (mem_filter.mp gm).2
    obtain ⟨S,hs,sc,zs⟩ := bad.fits_single (bad.full_support ▸ zr : z∈R.vertices)
    have avoidX := (lift hs sc ⟨z,zg,mem_union_left _ (zs (mem_singleton_self _))⟩).mono_left subset_union_right
    apply disjoint_union_right.mpr ⟨avoidX,?_⟩
    apply disjoint_left.mpr
    intro y yt yg
    obtain ⟨U,hu,uc,xu⟩ := bad.fits_single xr
    exact disjoint_left.mp (lift hu uc ⟨y,yg,mem_union_right _ yt⟩)
      (mem_union_left _ (xu (mem_singleton_self _))) xx

end AvoidingCore
end SparseTuran.HY
