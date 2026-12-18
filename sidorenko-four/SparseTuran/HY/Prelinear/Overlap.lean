import SparseTuran.HY.Middle.ShrinkPair
import SparseTuran.HY.Middle.TwoDegree

namespace SparseTuran.HY.Prelinear

open Finset Terminal

variable {V : Type*} [DecidableEq V] {H : Hypergraph V}

def NoBad (H : Hypergraph V) := ∀ F, ¬ Embedded H F
def MixedThin (H : Hypergraph V) :=
  ∀ e ∈ H.edges, ∀ f ∈ H.edges, e.card = 3 → f.card = 4 → (e ∩ f).card ≤ 1
def PairGap (H : Hypergraph V) :=
  ∀ e ∈ H.edges, ∀ f ∈ H.edges, e ≠ f → (e ∩ f).card + 2 ≤ e.card

theorem NoBad.sub (h : NoBad H) {K : Hypergraph V} (sub : K.edges ⊆ H.edges) : NoBad K :=
  fun F emb => h F ⟨emb.1.trans sub,emb.2⟩

theorem NoBad.zero (h : NoBad H) : 2*b0 H + b1 H = 0 :=
  correction_zero_of (fun F emb => (h F emb).elim)

/-- A quadratic point shared by two four-edges is impossible. Both new
triples after shrinking contain the other shared point. -/
theorem overlap_cubic (fail : MinimalFailure H) (noBad : NoBad H)
    {a b : Finset V} (ha : a ∈ H.edges) (hb : b ∈ H.edges) (ab : a ≠ b)
    (sa : a.card = 4) (sb : b.card = 4) {u v : V} (uv : u ≠ v)
    (ua : u ∈ a) (ub : u ∈ b) (va : v ∈ a) (vb : v ∈ b) : H.degree u = 3 := by
  have hu := H.contained _ ha ua
  have cap := fail.admissible.degree _ hu
  have two : ({a,b} : Family V) ⊆ H.pencil u := insert_subset_iff.mpr
    ⟨mem_filter.mpr ⟨ha,ua⟩,singleton_subset_iff.mpr (mem_filter.mpr ⟨hb,ub⟩)⟩
  by_contra no
  have pen := (eq_of_subset_of_card_le two (by change H.degree u ≤ _; simp [ab]; omega)).symm
  let J := H.shrink u (admissibleRoom fail.admissible)
  have edit : J.edges = _ := shrink_pair_edges (admissibleRoom fail.admissible) pen
  have corr := correction_one_point H J v (by
    intro F emb avoid
    have keep : F ⊆ H.edges := by
      intro e he
      have new := emb.1 he
      rw [edit] at new
      rcases mem_insert.mp new with ra|new
      · exact (avoid (mem_biUnion.mpr ⟨e,he,ra.symm ▸ mem_erase.mpr ⟨uv.symm,va⟩⟩)).elim
      rcases mem_insert.mp new with rb|new
      · exact (avoid (mem_biUnion.mpr ⟨e,he,rb.symm ▸ mem_erase.mpr ⟨uv.symm,vb⟩⟩)).elim
      · exact mem_of_mem_erase (mem_of_mem_erase new)
    exact (noBad F ⟨keep,emb.2⟩).elim)
  rw [noBad.zero] at corr
  have cost := fail.shrink_pair_cost ab pen (by omega) (by omega)
  change _ < _ + (2*b0 J+b1 J) at cost
  have ae : (a.erase u).card = 3 := by rw [card_erase_of_mem ua,sa]
  have be : (b.erase u).card = 3 := by rw [card_erase_of_mem ub,sb]
  simp [sa,sb,ae,be,edgeWeight] at cost
  omega

/-- The third edge at a point incident to two prescribed edges. -/
theorem third_at {a b : Finset V} {x : V} (cubic : H.degree x = 3) (ab : a ≠ b)
    (ha : a ∈ H.pencil x) (hb : b ∈ H.pencil x) :
    ∃ f, f ∈ H.edges ∧ x ∈ f ∧ f ≠ a ∧ f ≠ b ∧ H.pencil x = {a,b,f} := by
  let P := (H.pencil x).erase a
  have pe : P.card = 2 := by
    have count := card_erase_add_one ha
    change (H.pencil x).card = 3 at cubic
    change ((H.pencil x).erase a).card = 2
    omega
  have bp : b ∈ P := mem_erase.mpr ⟨ab.symm,hb⟩
  obtain ⟨f,fb,eq⟩ := partner pe bp
  have fp : f ∈ P := by simp [eq]
  obtain ⟨fa,hf⟩ := mem_erase.mp fp
  refine ⟨f,(mem_filter.mp hf).1,(mem_filter.mp hf).2,fa,fb,?_⟩
  calc
    H.pencil x = insert a P := (insert_erase ha).symm
    _ = _ := by rw [eq]

theorem third_ne_cases {a b f g : Finset V} {u v : V}
    (pu : H.pencil u = {a,b,f}) (pv : H.pencil v = {a,b,g}) (hhf : f ∈ H.edges)
    (hhg : g ∈ H.edges) (fa : f ≠ a) (fb : f ≠ b) (ga : g ≠ a) (gb : g ≠ b) (fg : f ≠ g) :
    u ∉ g ∧ v ∉ f := by
  constructor
  · intro ug
    have gP : g ∈ H.pencil u := mem_filter.mpr ⟨hhg,ug⟩
    simp [pu,ga,gb,fg.symm] at gP
  · intro vf
    have fP : f ∈ H.pencil v := mem_filter.mpr ⟨hhf,vf⟩
    simp [pv,fa,fb,fg] at fP

theorem lost_two (H : Hypergraph V) (u v : V) : lost H {u,v} = H.pencil u ∪ H.pencil v := by
  ext e
  simp [lost,Hypergraph.delete,Hypergraph.pencil,disjoint_insert_right]
  tauto

theorem third_shared (fail : MinimalFailure H) (noBad : NoBad H) {a b f : Finset V} {u v : V}
    (uv : u ≠ v) (ha : a ∈ H.edges) (ab : a ≠ b) (sa : a.card = 4) (sb : b.card = 4)
    (ua : u ∈ a) (ub : u ∈ b) (va : v ∈ a) (uf : u ∈ f) (fa : f ≠ a) (fb : f ≠ b)
    (pu : H.pencil u = {a,b,f}) (pv : H.pencil v = {a,b,f}) : False := by
  have lostEq : lost H {u,v} = {a,b,f} := by rw [lost_two,pu,pv,union_idempotent]
  have sub : ({u,v} : Finset V) ⊆ H.vertices := (insert_subset_iff.mpr
    ⟨ua,singleton_subset_iff.mpr va⟩).trans (H.contained a ha)
  have take : Hits (lost H {u,v}) {u} := by
    rw [lostEq]
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact ⟨u,ua,by simp⟩
    rcases mem_insert.mp he with rfl|he
    · exact ⟨u,ub,by simp⟩
    · exact ⟨u,mem_singleton.mp he ▸ uf,by simp⟩
  have cost := fail.cut_cost {u,v} sub (by simp) take
  have clear := (noBad.sub (K:=H.delete {u,v}) (filter_subset _ _)).zero
  rw [clear,lostEq] at cost
  have floor : 4 ≤ edgeWeight f.card := by unfold edgeWeight; split_ifs <;> omega
  simp [edgeSum,uv,ab,fa.symm,fb.symm,sa,sb] at cost
  simp [edgeWeight] at cost floor
  omega

end SparseTuran.HY.Prelinear
