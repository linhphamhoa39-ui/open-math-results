import SparseTuran.HY.ThreePortSelection
import SparseTuran.HY.PeelBound

namespace SparseTuran.HY
open Finset
variable {V : Type*} [DecidableEq V]

/-- A free edge with one attaching point leaves a private leaf in the preserved
edge. The other free edge supplies the second class of contact points avoided
by every optimum of the initial core. -/
theorem PortChoice.impossible {H B : Hypergraph V} {f g c : Finset V} {b : V}
    (h : PortChoice H B f g c b) (m : MinimalFailure H) (bad : Bad B)
    (sub : B.edges ⊆ H.edges) : False := by
  let K := H.delete B.vertices
  have fm : f ∈ boundary H B.edges := by simp [h.boundary_eq]
  have gs : g ∈ boundary H B.edges := by simp [h.boundary_eq]
  have cs : c ∈ boundary H B.edges := by simp [h.boundary_eq]
  have fh := (mem_sdiff.mp (mem_filter.mp fm).1).1
  have outside := (mem_sdiff.mp (mem_filter.mp fm).1).2
  have on : b∈f∩B.vertices := by rw [h.only]; simp
  obtain ⟨bf,bB⟩ := mem_inter.mp on
  have long : 3 ≤ f.card := by
    have rank := m.admissible.edge_size _ fh
    by_contra! low
    exact disjoint_left.mp (m.pair_avoids_bad bad sub fh (by omega) outside) bf bB
  have fresh : b ∉ K.vertices := fun k => (mem_sdiff.mp k).2 bB
  have nf : f ∉ K.edges := fun k => fresh (K.contained _ k bf)
  have core : AvoidingCore H K (f∪g) c := by
    constructor
    · exact filter_subset ..
    · intro d dh nk dc z zm
      obtain ⟨zd,zk⟩ := mem_inter.mp zm
      have dis : ¬Disjoint d B.vertices := fun sp => nk (mem_filter.mpr ⟨dh,sp⟩)
      have dr : d∉B.edges := fun hm => (mem_sdiff.mp zk).2 (B.contained _ hm zd)
      have dm : d∈boundary H B.edges := mem_filter.mpr ⟨mem_sdiff.mpr ⟨dh,dr⟩,bad.full_support ▸ dis⟩
      rw [h.boundary_eq] at dm
      simp only [mem_insert,mem_singleton] at dm
      rcases dm with rfl|rfl|eq
      · exact mem_union_left _ zd
      · exact mem_union_right _ zd
      · exact (dc eq).elim
    · intro T ht tc
      exact disjoint_union_right.mpr ⟨m.avoid_free bad sub h.free_f ht tc,m.avoid_free bad sub h.free_g ht tc⟩
  let P : Hypergraph V := ⟨insert b K.vertices,insert f K.edges,by
    intro d hd z zd
    rcases mem_insert.mp hd with rfl|k
    · by_cases zb : z∈B.vertices
      · exact mem_insert.mpr (Or.inl (mem_singleton.mp (h.only ▸ mem_inter.mpr ⟨zd,zb⟩)))
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨H.contained _ fh zd,zb⟩)
    · exact mem_insert_of_mem (K.contained _ k zd),by
    intro d hd
    rcases mem_insert.mp hd with rfl|k
    · exact H.nonempty _ fh
    · exact K.nonempty _ k⟩
  have ps : P.edges ⊆ H.edges := insert_subset fh (filter_subset ..)
  have bv : B.vertices ⊆ H.vertices := bad.full_support ▸ support_within sub
  have points : P.vertices ⊆ H.vertices := insert_subset (bv bB) sdiff_subset
  have ok : Admissible P := ⟨fun d hd => m.admissible.edge_size _ (ps hd),
    fun z hz => (card_le_card (filter_subset_filter _ ps)).trans (m.admissible.degree _ (points hz))⟩
  have vcount := card_sdiff_add_card_eq_card bv
  change K.vertices.card + B.vertices.card = H.vertices.card at vcount
  have pcount : P.vertices.card = K.vertices.card+1 := card_insert_of_not_mem fresh
  obtain ⟨d,dm,_⟩ := bad.on_edge _ bB
  have rank := (m.admissible.edge_size _ (sub dm)).1
  have cap := card_le_card (B.contained _ dm)
  have small : size P < size H := by
    have ec := card_le_card ps
    unfold size; omega
  have unc : 24*P.τ ≤ weight P := core.primitive_bound m fresh bf long rfl ok small
  obtain ⟨S,hs,sc,os⟩ := h.free_f
  obtain ⟨T,_,ht,tc⟩ := P.optimal
  have hit : Hits H.edges (S∪T) := by
    intro d dh
    by_cases dr : d∈B.edges
    · obtain ⟨z,zd,zs⟩ := hs _ dr; exact ⟨z,zd,mem_union_left _ zs⟩
    by_cases df : d=f
    · obtain ⟨z,zf,zt⟩ := ht _ (mem_insert_self f K.edges)
      exact ⟨z,df ▸ zf,mem_union_right _ zt⟩
    by_cases bd : d∈boundary H B.edges
    · obtain ⟨z,zd,zs⟩ := os _ (mem_erase.mpr ⟨df,bd⟩); exact ⟨z,zd,mem_union_left _ zs⟩
    have dis : Disjoint d B.vertices := by
      by_contra touch
      exact bd (mem_filter.mpr ⟨mem_sdiff.mpr ⟨dh,dr⟩,bad.full_support ▸ touch⟩)
    obtain ⟨z,zd,zt⟩ := ht _ (mem_insert_of_mem (mem_filter.mpr ⟨dh,dis⟩) : d∈P.edges)
    exact ⟨z,zd,mem_union_right _ zt⟩
  have tau := (H.tau_le hit).trans ((card_union_le ..).trans (Nat.add_le_add sc tc.le))
  have split := split_off_block bad sub
  have ed := split.edges
  change H.edges \ boundary H B.edges = B.edges ∪ K.edges at ed
  have dis : Disjoint B.edges K.edges := by
    apply disjoint_left.mpr
    intro d db dk
    obtain ⟨z,zd⟩ := B.nonempty _ db
    exact disjoint_left.mp (mem_filter.mp dk).2 zd (B.contained _ db zd)
  have outer : boundary H B.edges ⊆ H.edges := fun d hd => (mem_sdiff.mp (mem_filter.mp hd).1).1
  have bill := sum_sdiff outer (f:=fun d : Finset V => edgeWeight d.card)
  rw [ed,sum_union dis,h.boundary_eq] at bill
  simp [h.fg,h.fc,h.gc] at bill
  have inserted : (∑ d ∈ P.edges, edgeWeight d.card) = edgeWeight f.card + ∑ d∈K.edges, edgeWeight d.card :=
    sum_insert nf
  have exactB := bad.exact
  have w1 : 4≤edgeWeight g.card := by unfold edgeWeight; split_ifs <;> decide
  have w2 : 4≤edgeWeight c.card := by unfold edgeWeight; split_ifs <;> decide
  apply m.fails
  unfold Bound phi
  unfold weight at *
  omega

/-- Henning–Yeo Claim 7, with the disjoint three-pair transversal lemma as its
only family-specific premise beyond the already proved properties. -/
theorem MinimalFailure.atom_of_three_boundary_of_flex {H B : Hypergraph V} (m : MinimalFailure H)
    (bad : Bad B) (inside : B.edges ⊆ H.edges) (three : (boundary H B.edges).card=3)
    (flex : ThreePairFlex B) : Atom B := by
  by_contra nonatom
  obtain ⟨_,_,_,_,choice⟩ := m.port_choice bad inside nonatom three flex
  exact choice.impossible m bad inside

end SparseTuran.HY
