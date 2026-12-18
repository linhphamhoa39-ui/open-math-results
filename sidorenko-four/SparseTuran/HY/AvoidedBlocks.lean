import SparseTuran.HY.PairFrame

namespace SparseTuran.HY
open Finset
variable {V : Type*} [DecidableEq V]

/-- A local minimum transversal hitting the entire outside boundary occurs
inside a minimum transversal of the ambient graph. -/
theorem fits_of_local {K R : Hypergraph V} (bad : Bad R) (sub : R.edges ⊆ K.edges)
    {T : Finset V} (inside : Hits R.edges T) (cost : T.card ≤ R.τ)
    (out : Hits (boundary K R.edges) T) : Fits K T := by
  obtain ⟨U,_,hu,sz⟩ := K.optimal
  have localHit : Hits R.edges (U ∩ R.vertices) := by
    intro d hd
    obtain ⟨z,zd,zu⟩ := hu d (sub hd)
    exact ⟨z,zd,mem_inter.mpr ⟨zu,R.contained _ hd zd⟩⟩
  refine ⟨(U \ R.vertices) ∪ T,?_,?_,subset_union_right⟩
  · intro d hd
    by_cases dr : d ∈ R.edges
    · obtain ⟨z,zd,zt⟩ := inside d dr
      exact ⟨z,zd,mem_union_right _ zt⟩
    by_cases db : d ∈ boundary K R.edges
    · obtain ⟨z,zd,zt⟩ := out d db
      exact ⟨z,zd,mem_union_right _ zt⟩
    obtain ⟨z,zd,zu⟩ := hu d hd
    have nv : z ∉ R.vertices := fun zr => db (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hd,dr⟩,
      not_disjoint_iff.mpr ⟨z,zd,bad.full_support ▸ zr⟩⟩)
    exact ⟨z,zd,mem_union_left _ (mem_sdiff.mpr ⟨zu,nv⟩)⟩
  · have ub := card_union_le (U \ R.vertices) T
    have localSz := R.tau_le localHit
    have c := card_sdiff_add_card_inter U R.vertices
    omega

/-- If every optimum avoids X, an embedded bad block with at most one outside
edge contains at most one point of X. -/
theorem unique_avoided {K R : Hypergraph V} {X : Finset V} (bad : Bad R)
    (sub : R.edges ⊆ K.edges) (low : (boundary K R.edges).card ≤ 1)
    (avoid : ∀ T : Finset V, Hits K.edges T → T.card ≤ K.τ → Disjoint T X) :
    (R.vertices ∩ X).card ≤ 1 := by
  obtain ⟨L,r⟩ := bad.rooted
  have no {z : V} (zx : z ∈ X) {T : Finset V} (zt : z ∈ T)
      (hit : Hits R.edges T) (sz : T.card ≤ R.τ) (bd : Hits (boundary K R.edges) T) : False := by
    obtain ⟨U,hu,uc,tu⟩ := fits_of_local bad sub hit sz bd
    exact disjoint_left.mp (avoid U hu uc) (tu zt) zx
  apply card_le_one.mpr
  intro u hu v hv
  by_cases hb : (boundary K R.edges).Nonempty
  · obtain ⟨g,mg⟩ := hb
    have only : boundary K R.edges = {g} := Eq.symm
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr mg) (by simpa using low))
    obtain ⟨w,wg,wr'⟩ := not_disjoint_iff.mp (mem_filter.mp mg).2
    have wr : w ∈ R.vertices := bad.full_support ▸ wr'
    have mark (z : V) (hz : z ∈ R.vertices ∩ X) : {z,w} ∈ L := by
      by_contra missing
      obtain ⟨T,ht,tc,inT⟩ := r.fits_pair z (mem_inter.mp hz).1 w wr missing
      apply no (mem_inter.mp hz).2 (inT (by simp : z ∈ ({z,w} : Finset V))) ht tc
      intro e he
      have ew : e = g := mem_singleton.mp (only ▸ he)
      exact ⟨w,ew ▸ wg,inT (by simp)⟩
    exact r.unique_partner (mark u hu) (mark v hv)
  · obtain ⟨T,ht,tc,inT⟩ := bad.fits_single (mem_inter.mp hu).1
    exact (no (mem_inter.mp hu).2 (inT (mem_singleton_self _)) ht tc
      (fun g hg => (hb ⟨g,hg⟩).elim)).elim

namespace PairFrame
variable {H R : Hypergraph V} {s t : V} {e f : Finset V} (h : PairFrame H s t e f)
include h

/-- A residue block has the same outside edges in the original graph except
for the two deleted neighbour edges that touch the block. -/
theorem boundary_residue (bad : Bad R) (sub : R.edges ⊆ (H.delete {s,t}).edges) :
    boundary H R.edges = boundary (H.delete {s,t}) R.edges ∪
      (({e,f} : Family V).filter fun d => ¬ Disjoint d R.vertices) := by
  have pts : R.vertices ⊆ H.vertices \ {s,t} := bad.full_support ▸ support_within sub
  have avoid : Disjoint ({s,t} : Finset V) R.vertices :=
    disjoint_left.mpr fun _ on inside => (mem_sdiff.mp (pts inside)).2 on
  have out (d : Finset V) (eq : d = e ∨ d = f) : d ∉ R.edges := by
    intro dr
    have dis := (mem_filter.mp (sub dr)).2
    rcases eq with rfl|rfl
    · exact disjoint_left.mp dis h.left_inc.1 (by simp)
    · exact disjoint_left.mp dis h.right_inc.1 (by simp)
  ext d
  constructor
  · intro hd
    obtain ⟨dmem,meet'⟩ := mem_filter.mp hd
    obtain ⟨dh,notr⟩ := mem_sdiff.mp dmem
    have meet : ¬ Disjoint d R.vertices := bad.full_support ▸ meet'
    by_cases eq : d = e ∨ d = f
    · exact mem_union_right _ (mem_filter.mpr ⟨by simpa using eq,meet⟩)
    · have dp : d ≠ {s,t} := fun k => meet (k ▸ avoid)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨dh,h.outside dh dp (fun k => eq (Or.inl k)) (fun k => eq (Or.inr k))⟩,notr⟩,meet'⟩)
  · intro hd
    rcases mem_union.mp hd with old|two
    · obtain ⟨hm,touch⟩ := mem_filter.mp old
      obtain ⟨dh,nr⟩ := mem_sdiff.mp hm
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp dh).1,nr⟩,touch⟩
    · obtain ⟨hm,touch⟩ := mem_filter.mp two
      have ab : d = e ∨ d = f := by simpa using hm
      have dh : d ∈ H.edges := ab.elim (fun k => k ▸ h.left_mem) (fun k => k ▸ h.right_mem)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨dh,out d ab⟩,bad.full_support ▸ touch⟩

/-- A residue exception has exactly one neighbour point and one boundary edge.
If its neighbour point belongs to only one deleted edge, it lies on an old two-edge. -/
theorem residue_exception (m : MinimalFailure H) (bad : Bad R)
    (sub : R.edges ⊆ (H.delete {s,t}).edges) (small : (boundary (H.delete {s,t}) R.edges).card ≤ 1) :
    ∃ x ∈ (e ∪ f) \ {s,t}, x ∈ R.vertices ∧
      (boundary (H.delete {s,t}) R.edges).card = 1 ∧
      ((x ∈ e ∧ x ∈ f) ∨ ∃ d ∈ H.edges, d.card = 2 ∧ x ∈ d) := by
  let K := H.delete {s,t}
  change (boundary K R.edges).card ≤ 1 at small
  have within : R.vertices ⊆ K.vertices := bad.full_support ▸ support_within sub
  have old : R.edges ⊆ H.edges := sub.trans (filter_subset ..)
  have lower := m.two_boundary bad old
  have outer := h.boundary_residue bad sub
  let A := ({e,f} : Family V).filter fun d => ¬ Disjoint d R.vertices
  have near : A.Nonempty := by
    by_contra emp
    have empt : A = ∅ := not_nonempty_iff_eq_empty.mp emp
    change boundary H R.edges = boundary K R.edges ∪ A at outer
    rw [empt,union_empty] at outer
    rw [outer] at lower
    omega
  obtain ⟨g,gm⟩ := near
  obtain ⟨gp,touch⟩ := mem_filter.mp gm
  have ge : g = e ∨ g = f := by simpa using gp
  obtain ⟨x,xg,xr⟩ := not_disjoint_iff.mp touch
  have xx : x ∈ e ∪ f := ge.elim (fun eq => mem_union_left _ (eq ▸ xg)) (fun eq => mem_union_right _ (eq ▸ xg))
  have single := unique_avoided bad sub small (fun _ => h.residue_avoids m)
  have mark : x ∈ R.vertices ∩ (e ∪ f) := mem_inter.mpr ⟨xr,xx⟩
  have sole : R.vertices ∩ (e ∪ f) = {x} := Eq.symm
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr mark) (by simpa using single))
  have width : (boundary K R.edges).card = 1 := by
    by_contra ne
    have empty : boundary K R.edges = ∅ := card_eq_zero.mp (by omega)
    obtain ⟨T,ht,tc,inT⟩ := bad.fits_single xr
    have bHit : Hits (boundary K R.edges) T := by rw [empty]; intro d hd; simp at hd
    obtain ⟨U,hu,uc,tu⟩ := fits_of_local bad sub ht tc bHit
    exact disjoint_left.mp (h.residue_avoids m hu uc) (tu (inT (mem_singleton_self _))) xx
  refine ⟨x,mem_sdiff.mpr ⟨xx,(mem_sdiff.mp (within xr)).2⟩,xr,width,?_⟩
  by_cases shared : x ∈ e ∧ x ∈ f
  · exact Or.inl shared
  · right
    have one : A.card ≤ 1 := by
      apply card_le_one.mpr
      intro d hd k hk
      have tagged (i : Finset V) (hi : i ∈ A) : (i=e ∨ i=f) ∧ x∈i := by
        obtain ⟨im,it⟩ := mem_filter.mp hi
        have ab : i=e ∨ i=f := by simpa using im
        obtain ⟨y,yi,yr⟩ := not_disjoint_iff.mp it
        have yx : y ∈ e ∪ f := ab.elim (fun eq => mem_union_left _ (eq ▸ yi)) (fun eq => mem_union_right _ (eq ▸ yi))
        have same : y = x := mem_singleton.mp (sole ▸ mem_inter.mpr ⟨yr,yx⟩)
        exact ⟨ab,same ▸ yi⟩
      obtain ⟨dcase,xd⟩ := tagged d hd
      obtain ⟨kcase,xk⟩ := tagged k hk
      rcases dcase with rfl|rfl <;> rcases kcase with rfl|rfl <;> aesop
    have bound := card_union_le (boundary K R.edges) A
    change boundary H R.edges = boundary K R.edges ∪ A at outer
    have tw : (boundary H R.edges).card = 2 := by rw [← outer] at bound; omega
    obtain ⟨d,sz,rv,ed⟩ := m.atom_of_two_boundary bad old tw
    exact ⟨d,old (ed ▸ mem_singleton_self _),sz,rv ▸ xr⟩

end PairFrame
end SparseTuran.HY
