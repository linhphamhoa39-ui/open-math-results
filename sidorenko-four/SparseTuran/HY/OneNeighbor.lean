import SparseTuran.HY.PairFrame

namespace SparseTuran.HY
open Finset
variable {V : Type*} [DecidableEq V]

/-- A closed, nonempty component of a minimal failure cannot itself satisfy
the desired bound. -/
theorem MinimalFailure.no_closed_good {H P : Hypergraph V} (m : MinimalFailure H)
    (sub : P.edges ⊆ H.edges) (full : P.vertices = support P.edges)
    (non : P.vertices.Nonempty) (good : Bound P) (closed : boundary H P.edges = ∅) : False := by
  let K := H.delete P.vertices
  have within := support_within sub
  rw [← full] at within
  have split : Split H P K := by
    constructor
    · change H.vertices = P.vertices ∪ (H.vertices \ P.vertices)
      rw [union_comm,sdiff_union_of_subset within]
    · ext d
      constructor
      · intro dh
        by_cases dp : d ∈ P.edges
        · exact mem_union_left _ dp
        have dis : Disjoint d P.vertices := by
          by_contra meet
          have bd : d ∈ boundary H P.edges := mem_filter.mpr ⟨mem_sdiff.mpr ⟨dh,dp⟩,full ▸ meet⟩
          simp [closed] at bd
        exact mem_union_right _ (mem_filter.mpr ⟨dh,dis⟩)
      · intro hd
        exact (mem_union.mp hd).elim (fun p => sub p) (fun k => (mem_filter.mp k).1)
    · exact disjoint_left.mpr fun _ hp hk => (mem_sdiff.mp hk).2 hp
  exact m.fails (split.combine_bounds good (m.smaller K (split.flip.admissible_left m.admissible)
    (split.flip.smaller_left non)))

namespace PairFrame
variable {H : Hypergraph V} {s t : V} {e f : Finset V} (h : PairFrame H s t e f)
include h

theorem left_outside (m : MinimalFailure H) : (e \ {s,t}).Nonempty := by
  by_contra emp
  have ee : e ⊆ {s,t} := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp emp)
  have inside : e = {s} := (inter_eq_left.mpr ee).symm.trans h.left
  have sz := (m.admissible.edge_size _ h.left_mem).1
  simp [inside] at sz

theorem right_outside (m : MinimalFailure H) : (f \ {s,t}).Nonempty := by
  by_contra emp
  have ff : f ⊆ {s,t} := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp emp)
  have inside : f = {t} := (inter_eq_left.mpr ff).symm.trans h.right
  have sz := (m.admissible.edge_size _ h.right_mem).1
  simp [inside] at sz

/-- With one outside neighbour the three edges form a triangle. Any outside
edge hits it at the shared neighbour, which a minimum triangle cover can include. -/
theorem two_neighbors (m : MinimalFailure H) : 2 ≤ ((e ∪ f) \ {s,t}).card := by
  classical
  by_contra! low
  obtain ⟨x,xl⟩ := h.left_outside m
  have xx : x ∈ (e ∪ f) \ {s,t} := mem_sdiff.mpr
    ⟨mem_union_left _ (mem_sdiff.mp xl).1,(mem_sdiff.mp xl).2⟩
  have entire : (e ∪ f) \ {s,t} = {x} := Eq.symm
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr xx) (by simp; omega))
  have nx : x ∉ ({s,t} : Finset V) := (mem_sdiff.mp xl).2
  obtain ⟨y,yr⟩ := h.right_outside m
  have yx : y = x := mem_singleton.mp (entire ▸ (mem_sdiff.mpr
    ⟨mem_union_right _ (mem_sdiff.mp yr).1,(mem_sdiff.mp yr).2⟩ : y ∈ (e ∪ f) \ {s,t}))
  have xf : x ∈ f := yx ▸ (mem_sdiff.mp yr).1
  have xs : x ≠ s := fun q => nx (by simp [q])
  have xt : x ≠ t := fun q => nx (by simp [q])
  have eform : e = {s,x} := by
    ext z
    constructor
    · intro ze
      by_cases zp : z ∈ ({s,t} : Finset V)
      · exact mem_insert.mpr (Or.inl (mem_singleton.mp (h.left ▸ mem_inter.mpr ⟨ze,zp⟩)))
      · have zx : z = x := mem_singleton.mp (entire ▸ (mem_sdiff.mpr ⟨mem_union_left _ ze,zp⟩ : z ∈ (e∪f)\{s,t}))
        simp [zx]
    · intro zz
      exact (mem_insert.mp zz).elim (fun eq => eq ▸ h.left_inc.1)
        (fun k => (mem_singleton.mp k) ▸ (mem_sdiff.mp xl).1)
  have fform : f = {t,x} := by
    ext z
    constructor
    · intro zf
      by_cases zp : z ∈ ({s,t} : Finset V)
      · exact mem_insert.mpr (Or.inl (mem_singleton.mp (h.right ▸ mem_inter.mpr ⟨zf,zp⟩)))
      · have zx : z = x := mem_singleton.mp (entire ▸ (mem_sdiff.mpr ⟨mem_union_right _ zf,zp⟩ : z ∈ (e∪f)\{s,t}))
        simp [zx]
    · intro zz
      exact (mem_insert.mp zz).elim (fun eq => eq ▸ h.right_inc.1) (fun k => (mem_singleton.mp k) ▸ xf)
  let D : Family V := {{s,t},e,f}
  have sub : D ⊆ H.edges := insert_subset h.main (insert_subset h.left_mem (singleton_subset_iff.mpr h.right_mem))
  let P := Hypergraph.onSupport D (fun d hd => H.nonempty _ (sub hd))
  have pts : P.vertices = {s,t,x} := by
    ext z; simp [P,Hypergraph.onSupport,D,eform,fform]
  have cover : Hits P.edges {s,x} := by
    intro g hg
    change g ∈ D at hg
    simp only [D,mem_insert,mem_singleton] at hg
    rcases hg with rfl|rfl|rfl
    · exact ⟨s,by simp,by simp⟩
    · exact ⟨s,h.left_inc.1,by simp⟩
    · exact ⟨x,xf,by simp⟩
  have tau : P.τ = 2 := by
    have ub := P.tau_le cover
    have c : ({s,x} : Finset V).card = 2 := by simp [xs.symm]
    rw [c] at ub
    by_contra ne
    obtain ⟨T,_,ht,tc⟩ := P.optimal
    have one : T.card ≤ 1 := by omega
    obtain ⟨a,ap,at'⟩ := ht {s,t} (show _ ∈ D by simp [D])
    have only : T = {a} := Eq.symm (eq_of_subset_of_card_le (singleton_subset_iff.mpr at') (by simpa using one))
    have ae := ht e (show _ ∈ D by simp [D])
    have af := ht f (show _ ∈ D by simp [D])
    simp [only,eform,fform] at ae af
    simp only [mem_insert,mem_singleton] at ap
    have st := h.distinct
    rcases ap with rfl|rfl
    · exact af.elim st (fun ax => xs ax.symm)
    · exact ae.elim st.symm (fun ax => xt ax.symm)
  by_cases has : (boundary H P.edges).Nonempty
  · apply m.critical.obstructs_boundary sub rfl has cover (by rw [tau]; simp [xs.symm])
    intro g hg
    obtain ⟨gm,touch⟩ := mem_filter.mp hg
    obtain ⟨gh,ng⟩ := mem_sdiff.mp gm
    change g ∉ D at ng
    simp only [D,mem_insert,mem_singleton,not_or] at ng
    have dis := h.outside gh ng.1 ng.2.1 ng.2.2
    obtain ⟨z,zg,zv⟩ := not_disjoint_iff.mp touch
    change z ∈ P.vertices at zv
    rw [pts] at zv
    simp only [mem_insert,mem_singleton] at zv
    rcases zv with rfl|rfl|rfl
    · exact (disjoint_left.mp dis zg (by simp)).elim
    · exact (disjoint_left.mp dis zg (by simp)).elim
    · exact ⟨z,zg,by simp⟩
  · apply m.no_closed_good sub (P:=P) rfl (pts ▸ insert_nonempty ..) _ (not_nonempty_iff_eq_empty.mp has)
    have weightD : weight P = 48 := by
      unfold weight
      change 6*P.vertices.card + (∑ d ∈ D, edgeWeight d.card) = 48
      rw [pts]
      have ec : e.card = 2 := by simp [eform,xs.symm]
      have fc : f.card = 2 := by simp [fform,xt.symm]
      simp [D,h.difference.1,h.difference.2.1,h.difference.2.2,h.distinct,xs.symm,xt.symm,ec,fc,edgeWeight]
    unfold Bound phi
    rw [tau,weightD]
    omega

end PairFrame
end SparseTuran.HY
