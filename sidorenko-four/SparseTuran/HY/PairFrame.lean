import SparseTuran.HY.TwoBoundary
import SparseTuran.HY.Terminal.Patch

namespace SparseTuran.HY
open Finset
variable {V : Type*} [DecidableEq V]

/-- A two-edge with two and only two outside edges, one at each endpoint. -/
structure PairFrame (H : Hypergraph V) (s t : V) (e f : Finset V) : Prop where
  distinct : s ≠ t
  main : {s,t} ∈ H.edges
  bound : boundary H {{s,t}} = {e,f}
  left : e ∩ {s,t} = {s}
  right : f ∩ {s,t} = {t}

theorem MinimalFailure.frame_of_two_boundary {H B : Hypergraph V} (m : MinimalFailure H)
    (bad : Bad B) (sub : B.edges ⊆ H.edges) (two : (boundary H B.edges).card = 2) :
    ∃ s t e f, B.vertices = {s,t} ∧ B.edges = {{s,t}} ∧ PairFrame H s t e f := by
  obtain ⟨p,sz,bv,be⟩ := m.atom_of_two_boundary bad sub two
  obtain ⟨e,f,_,eq⟩ := card_eq_two.mp two
  have root : Rooted B {p} := .atom sz bv be
  obtain ⟨s,t,ne,mark,es,ft⟩ := m.critical.two_boundary_ports root sub eq
  have st : {s,t} = p := mem_singleton.mp mark
  rw [← st] at bv be
  refine ⟨s,t,e,f,bv,be,ne,sub (be ▸ mem_singleton_self _),be ▸ eq,?_,?_⟩
  · simpa only [bv] using es
  · simpa only [bv] using ft

namespace PairFrame
variable {H : Hypergraph V} {s t : V} {e f : Finset V} (h : PairFrame H s t e f)
include h

theorem left_mem : e ∈ H.edges := (mem_sdiff.mp (mem_filter.mp
  (show e ∈ boundary H {{s,t}} by simp [h.bound])).1).1
theorem right_mem : f ∈ H.edges := (mem_sdiff.mp (mem_filter.mp
  (show f ∈ boundary H {{s,t}} by simp [h.bound])).1).1

theorem left_inc : s ∈ e ∧ t ∉ e := by
  have m : s ∈ e ∩ {s,t} := h.left ▸ mem_singleton_self _
  refine ⟨(mem_inter.mp m).1,fun te => h.distinct.symm ?_⟩
  exact mem_singleton.mp (h.left ▸ (mem_inter.mpr ⟨te,by simp⟩ : t ∈ e ∩ {s,t}))

theorem right_inc : t ∈ f ∧ s ∉ f := by
  have m : t ∈ f ∩ {s,t} := by rw [h.right]; simp
  refine ⟨(mem_inter.mp m).1,fun sf => h.distinct ?_⟩
  exact mem_singleton.mp (h.right ▸ (mem_inter.mpr ⟨sf,by simp⟩ : s ∈ f ∩ {s,t}))

theorem difference : e ≠ f ∧ ({s,t} : Finset V) ≠ e ∧ ({s,t} : Finset V) ≠ f := by
  exact ⟨fun eq => h.right_inc.2 (eq ▸ h.left_inc.1),
    fun eq => h.left_inc.2 (eq ▸ (by simp : t ∈ ({s,t} : Finset V))),
    fun eq => h.right_inc.2 (eq ▸ (by simp : s ∈ ({s,t} : Finset V)))⟩

theorem outside {g : Finset V} (gh : g ∈ H.edges) (gp : g ≠ {s,t}) (ge : g ≠ e) (gf : g ≠ f) :
    Disjoint g {s,t} := by
  by_contra touch
  have hm : g ∈ boundary H {{s,t}} := mem_filter.mpr ⟨mem_sdiff.mpr ⟨gh,by simpa using gp⟩,
    by simpa [support] using touch⟩
  simp [h.bound,ge,gf] at hm

omit h in
theorem residue_sub : (H.delete {s,t}).edges ⊆ H.edges := filter_subset _ _

theorem remaining : H.edges = insert {s,t} (insert e (insert f (H.delete {s,t}).edges)) := by
  ext g
  constructor
  · intro gh
    by_cases gp : g = {s,t}
    · simp [gp]
    by_cases ge : g = e
    · simp [ge]
    by_cases gf : g = f
    · simp [gf]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_filter.mpr ⟨gh,h.outside gh gp ge gf⟩)))
  · intro hg
    simp only [mem_insert] at hg
    rcases hg with rfl|rfl|rfl|old
    · exact h.main
    · exact h.left_mem
    · exact h.right_mem
    · exact (mem_filter.mp old).1

theorem lift_of_meeting {T : Finset V} (hit : Hits (H.delete {s,t}).edges T) {x : V}
    (xt : x ∈ T) (xx : x ∈ e ∪ f) : H.τ ≤ T.card + 1 := by
  have lift (u : V) (up : u ∈ ({s,t} : Finset V)) (l : x ∈ e ∨ u ∈ e) (r : x ∈ f ∨ u ∈ f) :
      H.τ ≤ T.card + 1 := by
    apply le_trans _ (card_insert_le u T)
    apply H.tau_le
    intro g hg
    rw [h.remaining] at hg
    simp only [mem_insert] at hg
    rcases hg with rfl|rfl|rfl|old
    · exact ⟨u,up,mem_insert_self ..⟩
    · rcases l with left|left
      · exact ⟨x,left,mem_insert_of_mem xt⟩
      · exact ⟨u,left,mem_insert_self ..⟩
    · rcases r with right|right
      · exact ⟨x,right,mem_insert_of_mem xt⟩
      · exact ⟨u,right,mem_insert_self ..⟩
    · obtain ⟨v,vg,vt⟩ := hit g old
      exact ⟨v,vg,mem_insert_of_mem vt⟩
  rcases mem_union.mp xx with xe|xf
  · exact lift t (by simp) (Or.inl xe) (Or.inr h.right_inc.1)
  · exact lift s (by simp) (Or.inr h.left_inc.1) (Or.inl xf)

/-- Optima of the residue cannot hit either neighbour edge. Discarding the two
outside edges leaves a disjoint atom carrying 24 units of potential. -/
theorem residue_avoids (m : MinimalFailure H) {T : Finset V}
    (hit : Hits (H.delete {s,t}).edges T) (sz : T.card ≤ (H.delete {s,t}).τ) :
    Disjoint T (e ∪ f) := by
  by_contra touch
  obtain ⟨x,xt,xx⟩ := not_disjoint_iff.mp touch
  let K := H.delete {s,t}
  let P : Hypergraph V := ⟨{s,t},{{s,t}},fun d hd => mem_singleton.mp hd ▸ Subset.rfl,
    fun d hd => mem_singleton.mp hd ▸ insert_nonempty ..⟩
  let G := discard (discard H e) f
  have split : Split G P K := by
    constructor
    · change H.vertices = {s,t} ∪ (H.vertices \ {s,t})
      have sub := H.contained _ h.main
      ext z; simp only [mem_union,mem_sdiff]; by_cases zp : z ∈ ({s,t} : Finset V)
      · simp [zp,sub zp]
      · simp [zp]
    · change ((H.edges.erase e).erase f) = {{s,t}} ∪ (H.delete {s,t}).edges
      ext d
      simp only [mem_erase,mem_union,mem_singleton]
      by_cases dm : d = {s,t}
      · subst d; simp [h.difference,h.main]
      by_cases de : d = e
      · subst d
        have dis : ¬ Disjoint e {s,t} := not_disjoint_iff.mpr ⟨s,h.left_inc.1,by simp⟩
        have out : e ∉ (H.delete {s,t}).edges := fun k => dis (mem_filter.mp k).2
        simp [dm,out]
      by_cases df : d = f
      · subst d
        have dis : ¬ Disjoint f {s,t} := not_disjoint_iff.mpr ⟨t,h.right_inc.1,by simp⟩
        have out : f ∉ (H.delete {s,t}).edges := fun k => dis (mem_filter.mp k).2
        simp [dm,out]
      rw [or_iff_right dm]
      exact ⟨fun hd => mem_filter.mpr ⟨hd.2.2,h.outside hd.2.2 dm de df⟩,fun hd => ⟨df,de,(mem_filter.mp hd).1⟩⟩
    · exact disjoint_left.mpr fun _ zp zk => (mem_sdiff.mp zk).2 zp
  have mono : phi G ≤ phi H := by
    have first : phi (discard H e) ≤ phi H :=
      phi_delete_edge h.left_mem rfl rfl (m.admissible.edge_size e h.left_mem)
    have fm : f ∈ (discard H e).edges := mem_erase.mpr ⟨h.difference.1.symm,h.right_mem⟩
    exact le_trans (phi_delete_edge fm rfl rfl (m.admissible.edge_size f h.right_mem)) first
  have A : Atom P := ⟨{s,t},by simp [h.distinct],rfl,rfl⟩
  have budget := (Bad.atom A).bound
  have one := A.tau
  unfold Bound at budget
  rw [one] at budget
  have phiBudget := split.phi_le.trans mono
  have lift : H.τ ≤ K.τ + 1 := (h.lift_of_meeting hit xt xx).trans (Nat.add_le_add_right sz 1)
  have ok : Admissible K := ⟨fun g hg => m.admissible.edge_size g (mem_filter.mp hg).1,
    fun v hv => (card_le_card (filter_subset_filter _ (filter_subset ..))).trans
      (m.admissible.degree v (mem_sdiff.mp hv).1)⟩
  have vc := card_sdiff_add_card_eq_card (H.contained _ h.main)
  have dec : size K < size H := by
    have ec := card_le_card (residue_sub (H:=H) (s:=s) (t:=t))
    have pc : ({s,t} : Finset V).card = 2 := by simp [h.distinct]
    change (H.vertices \ {s,t}).card + (H.delete {s,t}).edges.card < H.vertices.card + H.edges.card
    omega
  have low := m.insufficient ok dec lift
  omega

/-- Subclaim 3(c). No edge is contained in the outside neighbourhood. -/
theorem no_edge_within (m : MinimalFailure H) {d : Finset V} (hd : d ∈ H.edges) :
    ¬ d ⊆ (e ∪ f) \ {s,t} := by
  intro sub
  have dis : Disjoint d {s,t} := disjoint_left.mpr fun _ hx => (mem_sdiff.mp (sub hx)).2
  obtain ⟨T,_,ht,sz⟩ := (H.delete {s,t}).optimal
  obtain ⟨z,zd,zt⟩ := ht d (mem_filter.mpr ⟨hd,dis⟩)
  exact disjoint_left.mp (h.residue_avoids m ht sz.le) zt (mem_sdiff.mp (sub zd)).1

end PairFrame
end SparseTuran.HY
