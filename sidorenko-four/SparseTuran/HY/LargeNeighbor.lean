import SparseTuran.HY.NeighborPatch
import SparseTuran.HY.Shield

namespace SparseTuran.HY
open Finset Terminal
variable {V : Type*} [DecidableEq V]

namespace PairFrame
variable {H R : Hypergraph V} {s t : V} {e f u : Finset V} (h : PairFrame H s t e f)
include h

private theorem exclude_containing (m : MinimalFailure H) (sub : u ⊆ (e ∪ f) \ {s,t})
    (pos : u.Nonempty) (width : u.card = 4) (el : e.card ≠ 2) (fl : f.card ≠ 2)
    (pairs : ∀ x ∈ u, ∃ d ∈ H.edges, d.card = 2 ∧ x ∈ d) (bad : Bad R)
    (inc : u ∈ R.edges) :
    2 ≤ (boundary (h.patch sub pos).graph R.edges).card := by
  obtain ⟨q,qu,sz,clear⟩ := bad.shield u inc
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp sz
  have xq : x ∈ q := by simp [eq]
  have yq : y ∈ q := by simp [eq]
  obtain ⟨a,ah,ac,xa⟩ := pairs x (qu xq)
  obtain ⟨b,bh,bc,yb⟩ := pairs y (qu yq)
  have ab : a ≠ b := by
    rintro rfl
    have subset : {x,y} ⊆ a := insert_subset xa (singleton_subset_iff.mpr yb)
    have same : {x,y} = a := eq_of_subset_of_card_le subset (by simp [ne,ac])
    exact h.no_edge_within m ah (same ▸ eq ▸ qu.trans sub)
  have bd (d : Finset V) (z : V) (zq : z ∈ q) (dh : d ∈ H.edges) (dc : d.card = 2) (zd : z ∈ d) :
      d ∈ boundary (h.patch sub pos).graph R.edges := by
    have zz := sub (qu zq)
    have dp : d ≠ {s,t} := fun i => (mem_sdiff.mp zz).2 (i ▸ zd)
    have de : d ≠ e := fun i => el (i ▸ dc)
    have df : d ≠ f := fun i => fl (i ▸ dc)
    have du : d ≠ u := fun i => by rw [i,width] at dc; omega
    have dk := h.outside dh dp de df
    have key : d ∈ (h.patch sub pos).graph.edges :=
      h.patch_edges sub pos ▸ mem_insert_of_mem (mem_filter.mpr ⟨dh,dk⟩)
    have nr : d ∉ R.edges := fun dr => disjoint_left.mp (clear d dr dc du) zq zd
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨key,nr⟩,not_disjoint_iff.mpr
      ⟨z,zd,mem_biUnion.mpr ⟨u,inc,qu zq⟩⟩⟩
  have lower := card_le_card (insert_subset (bd a x xq ah ac xa) (singleton_subset_iff.mpr (bd b y yq bh bc yb)))
  simpa [ab] using lower

private theorem outside_charge (m : MinimalFailure H) (sub : u ⊆ (e ∪ f) \ {s,t})
    (pos : u.Nonempty) (ban : ∀ (R : Hypergraph V), Bad R →
      R.edges ⊆ (h.patch sub pos).graph.edges → u ∈ R.edges →
      2 ≤ (boundary (h.patch sub pos).graph R.edges).card) :
    2*b0 (h.patch sub pos).graph + b1 (h.patch sub pos).graph ≤ (((e ∪ f) \ {s,t}) \ u).card := by
  classical
  let K := (h.patch sub pos).graph
  let A := ((e ∪ f) \ {s,t}) \ u
  have info {i : ℕ} (small : i ≤ 1) {F : Family V} (hm : F ∈ blocks K i) :
      i=1 ∧ ∃ x ∈ A, x ∈ support F := by
    obtain ⟨ins,⟨R,bad,rfl,full⟩,b⟩ := mem_blocks.mp hm
    by_cases has : u ∈ R.edges
    · have no : 2 ≤ (boundary K R.edges).card := ban R bad ins has
      omega
    · obtain ⟨size,x,xx,xr,_⟩ := h.patch_avoider sub pos m bad ins has (b ▸ small)
      exact ⟨b ▸ size,x,xx,full ▸ xr⟩
  have zero : blocks K 0 = ∅ := eq_empty_of_forall_not_mem (fun F hf => by
    have wrong := (info (by decide : 0 ≤ 1) hf).1; omega)
  change 2*b0 K + b1 K ≤ A.card
  rw [show b0 K = 0 by simp [b0,zero],Nat.mul_zero,Nat.zero_add]
  apply Finset.sup_le
  intro M hm
  obtain ⟨within,apart⟩ := mem_packings.mp hm
  have hit (F : M) := (info (by decide : 1 ≤ 1) (within F.property)).2
  let pick (F : M) : A := ⟨(hit F).choose,(hit F).choose_spec.1⟩
  apply card_le_card_of_injective (f:=pick)
  intro F G equal
  apply Subtype.ext
  by_contra ne
  have sep := apart F.val F.property G.val G.property ne
  have same : (pick F).val = (pick G).val := congrArg Subtype.val equal
  change (hit F).choose = (hit G).choose at same
  exact disjoint_left.mp sep (hit F).choose_spec.2 (same ▸ (hit G).choose_spec.2)

theorem large_impossible (m : MinimalFailure H) (many : 5 ≤ ((e ∪ f) \ {s,t}).card) : False := by
  classical
  let X := (e ∪ f) \ {s,t}
  let A := X.filter (fun x => ∃ d ∈ H.edges, d.card = 2 ∧ x ∈ d)
  have both : {s,t} ⊆ e ∪ f := insert_subset (mem_union_left _ h.left_inc.1)
    (singleton_subset_iff.mpr (mem_union_right _ h.right_inc.1))
  have count := card_sdiff_add_card_eq_card both
  have common := card_union_add_card_inter e f
  have mainSize : ({s,t} : Finset V).card = 2 := by simp [h.distinct]
  rw [mainSize] at count
  change X.card + 2 = _ at count
  change 5 ≤ X.card at many
  have ew := m.admissible.edge_size _ h.left_mem
  have fw := m.admissible.edge_size _ h.right_mem
  have upper : X.card ≤ 6 := by omega
  have sep : (e ∩ f).card ≤ 1 := by omega
  have el : e.card ≠ 2 := by omega
  have fl : f.card ≠ 2 := by omega
  have paid (u : Finset V) (thin : u ⊆ X) (us : u.card = 4) (pos : u.Nonempty)
      (budget : 2*b0 (h.patch thin pos).graph + b1 (h.patch thin pos).graph ≤ 2) : False := by
    have cost := h.patch_cost thin pos m (by omega)
    simp [us,edgeWeight,el,fl] at cost
    split_ifs at cost <;> omega
  by_cases few : A.card ≤ 3
  · have cs : e ∩ f ⊆ X := by
      intro x hx
      obtain ⟨xe,xf⟩ := mem_inter.mp hx
      apply mem_sdiff.mpr ⟨mem_union_left _ xe,?_⟩
      intro xx
      rcases mem_insert.mp xx with rfl|q
      · exact h.right_inc.2 xf
      · exact h.left_inc.2 ((mem_singleton.mp q) ▸ xe)
    have sub : A ∪ (e ∩ f) ⊆ X := union_subset (filter_subset ..) cs
    have budget := card_union_le A (e∩f)
    obtain ⟨u,cu,thin,us⟩ := exists_subsuperset_card_eq sub (n:=4) (by omega) (by omega)
    have pos : u.Nonempty := card_pos.mp (by omega)
    apply paid u thin us pos (h.patch_covered thin pos m ?_)
    intro x xx site
    rcases site with shared|two
    · exact cu (mem_union_right _ (mem_inter.mpr shared))
    · exact cu (mem_union_left _ (mem_filter.mpr ⟨xx,two⟩))
  · obtain ⟨u,ua,us⟩ := exists_subset_card_eq (s:=A) (n:=4) (by omega)
    have thin : u ⊆ X := ua.trans (filter_subset ..)
    have pos : u.Nonempty := card_pos.mp (by omega)
    have pairs (x : V) (hx : x ∈ u) := (mem_filter.mp (ua hx)).2
    have cost := h.outside_charge m thin pos (fun R bad _ inc =>
      h.exclude_containing m thin pos us el fl pairs bad inc)
    have remove := card_sdiff_add_card_eq_card thin
    apply paid u thin us pos
    change _ ≤ (X \ u).card at cost
    omega

end PairFrame
end SparseTuran.HY
