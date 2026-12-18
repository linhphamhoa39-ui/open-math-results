import SparseTuran.HY.AvoidedBlocks
import SparseTuran.HY.Middle.Charge

namespace SparseTuran.HY
open Finset Terminal
variable {V : Type*} [DecidableEq V]

namespace PairFrame
variable {H R : Hypergraph V} {s t : V} {e f u : Finset V} (h : PairFrame H s t e f)

/-- Replace the attaching pair and its two neighbours by a single edge in the
outside neighbourhood. -/
def patch (sub : u ⊆ (e ∪ f) \ {s,t}) (pos : u.Nonempty) : Patch H where
  vertices := {s,t}
  old := {{s,t},e,f}
  add := {u}
  within := H.contained _ h.main
  oldSub := insert_subset h.main (insert_subset h.left_mem (singleton_subset_iff.mpr h.right_mem))
  keepSupported := by
    intro d hd
    obtain ⟨dh,nd⟩ := mem_sdiff.mp hd
    simp only [mem_insert,mem_singleton,not_or] at nd
    exact h.outside dh nd.1 nd.2.1 nd.2.2
  addSupported := by
    intro d hd x xd
    obtain rfl := mem_singleton.mp hd
    obtain ⟨xn,np⟩ := mem_sdiff.mp (sub xd)
    exact mem_sdiff.mpr ⟨(union_subset (H.contained _ h.left_mem) (H.contained _ h.right_mem)) xn,np⟩
  addNonempty := fun _ hm => mem_singleton.mp hm ▸ pos

variable (sub : u ⊆ (e ∪ f) \ {s,t}) (pos : u.Nonempty)

theorem patch_edges : (h.patch sub pos).graph.edges = insert u (H.delete {s,t}).edges := by
  ext d
  change d ∈ H.edges \ {{s,t},e,f} ∪ {u} ↔ _
  simp only [mem_union,mem_sdiff,mem_singleton,mem_insert,not_or]
  constructor
  · rintro (⟨dh,dp,de,df⟩|du)
    · exact Or.inr (mem_filter.mpr ⟨dh,h.outside dh dp de df⟩)
    · exact Or.inl du
  · rintro (du|dk)
    · exact Or.inr du
    · obtain ⟨dh,dis⟩ := mem_filter.mp dk
      refine Or.inl ⟨dh,?_,?_,?_⟩
      · rintro rfl; exact disjoint_left.mp dis (mem_insert_self ..) (mem_insert_self ..)
      · rintro rfl; exact disjoint_left.mp dis h.left_inc.1 (by simp)
      · rintro rfl; exact disjoint_left.mp dis h.right_inc.1 (by simp)

theorem patch_cost (m : MinimalFailure H) (width : 2 ≤ u.card ∧ u.card ≤ 4) :
    22 + edgeWeight e.card + edgeWeight f.card <
      24 + edgeWeight u.card + (2*b0 (h.patch sub pos).graph + b1 (h.patch sub pos).graph) := by
  let P := h.patch sub pos
  have ok : Admissible P.graph := by
    apply P.admissible m.admissible
    · intro d hd; exact mem_singleton.mp hd ▸ width
    · intro x hx
      change (({u} : Family V).filter (x ∈ ·)).card ≤ _
      by_cases xu : x ∈ u
      · rw [filter_singleton,if_pos xu,card_singleton]
        obtain xe|xf := mem_union.mp (mem_sdiff.mp (sub xu)).1
        · exact card_pos.mpr ⟨e,mem_filter.mpr ⟨by simp [P,patch],xe⟩⟩
        · exact card_pos.mpr ⟨f,mem_filter.mpr ⟨by simp [P,patch],xf⟩⟩
      · simp [filter_singleton,xu]
  have lift : H.τ ≤ P.graph.τ+1 := by
    obtain ⟨T,_,ht,tc⟩ := P.graph.optimal
    obtain ⟨x,xu,xt⟩ := ht u (h.patch_edges sub pos ▸ mem_insert_self ..)
    have oldhit : Hits (H.delete {s,t}).edges T :=
      fun d hd => ht d (h.patch_edges sub pos ▸ mem_insert_of_mem hd)
    exact (h.lift_of_meeting oldhit xt (mem_sdiff.mp (sub xu)).1).trans (by rw [tc])
  by_contra! fits
  apply Patch.contradiction m P ok lift
  · simp [P,patch,h.distinct,h.difference.1,h.difference.2.1,h.difference.2.2]
  · change 24*1 + edgeSum {u} + _ ≤ 6*({s,t} : Finset V).card + edgeSum {{s,t},e,f}
    simp [edgeSum,h.distinct,h.difference.1,h.difference.2.1,h.difference.2.2]
    change _ ≤ 12 + (10 + _)
    dsimp only [P] at *
    omega

theorem patch_avoider (m : MinimalFailure H) (bad : Bad R)
    (inside : R.edges ⊆ (h.patch sub pos).graph.edges) (miss : u ∉ R.edges)
    (low : (boundary (h.patch sub pos).graph R.edges).card ≤ 1) :
    (boundary (h.patch sub pos).graph R.edges).card = 1 ∧
      ∃ x ∈ ((e ∪ f) \ {s,t}) \ u, x ∈ R.vertices ∧
        ((x ∈ e ∧ x ∈ f) ∨ ∃ d ∈ H.edges, d.card = 2 ∧ x ∈ d) := by
  let P := (h.patch sub pos).graph
  let K := H.delete {s,t}
  have edit := h.patch_edges sub pos
  have old : R.edges ⊆ K.edges := by
    intro d hd
    have inc := inside hd
    rw [edit] at inc
    exact (mem_insert.mp inc).resolve_left (fun eq => miss (eq ▸ hd))
  have bounds : boundary K R.edges ⊆ boundary P R.edges := by
    intro d hd
    obtain ⟨dm,touch⟩ := mem_filter.mp hd
    obtain ⟨dk,nr⟩ := mem_sdiff.mp dm
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨edit ▸ mem_insert_of_mem dk,nr⟩,touch⟩
  obtain ⟨x,xx,xr,c,site⟩ := h.residue_exception m bad old ((card_le_card bounds).trans low)
  change (boundary P R.edges).card ≤ 1 at low
  change (boundary K R.edges).card = 1 at c
  have equal : boundary K R.edges = boundary P R.edges := eq_of_subset_of_card_le bounds (by omega)
  have nu : u ∉ K.edges := fun k => h.no_edge_within m (mem_filter.mp k).1 sub
  have xu : x ∉ u := by
    intro yes
    have mem : u ∈ boundary P R.edges := mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨edit ▸ mem_insert_self ..,miss⟩,not_disjoint_iff.mpr ⟨x,yes,bad.full_support ▸ xr⟩⟩
    exact nu (mem_sdiff.mp (mem_filter.mp (equal ▸ mem)).1).1
  exact ⟨equal ▸ c,x,mem_sdiff.mpr ⟨xx,xu⟩,xr,site⟩

/-- If the new edge covers every possible exceptional contact point, all
positive-credit exceptions use it and a packing earns at most two. -/
theorem patch_covered (m : MinimalFailure H)
    (cover : ∀ x ∈ (e ∪ f) \ {s,t},
      (x ∈ e ∧ x ∈ f) ∨ (∃ d ∈ H.edges, d.card = 2 ∧ x ∈ d) → x ∈ u) :
    2*b0 (h.patch sub pos).graph + b1 (h.patch sub pos).graph ≤ 2 := by
  obtain ⟨v,vu⟩ := pos
  have result := correction_one_point H (h.patch sub ⟨v,vu⟩).graph v
  rw [m.b0_zero,m.b1_zero] at result
  apply result
  rintro F ⟨inside,⟨R,bad,rfl,full⟩⟩ avoid
  have miss : u ∉ R.edges := fun inc => avoid (mem_biUnion.mpr ⟨u,inc,vu⟩)
  have old : R.edges ⊆ H.edges := by
    intro d hd
    have inc := inside hd
    rw [h.patch_edges] at inc
    exact (mem_filter.mp ((mem_insert.mp inc).resolve_left (fun eq => miss (eq ▸ hd)))).1
  refine ⟨⟨old,⟨R,bad,rfl,full⟩⟩,?_⟩
  by_contra! excess
  have small : (boundary (h.patch sub ⟨v,vu⟩).graph R.edges).card ≤ 1 := by unfold credit at excess; omega
  obtain ⟨_,x,xn,_,site⟩ := h.patch_avoider sub ⟨v,vu⟩ m bad inside miss small
  exact (mem_sdiff.mp xn).2 (cover x (mem_sdiff.mp xn).1 site)

end PairFrame
end SparseTuran.HY
