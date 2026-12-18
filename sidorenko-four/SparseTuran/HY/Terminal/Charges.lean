import SparseTuran.HY.Terminal.Reduction

namespace SparseTuran.HY.Terminal

open Finset

variable {V : Type*} [DecidableEq V]

def LegalSizes (H : Hypergraph V) := ∀ e ∈ H.edges, e.card = 3 ∨ e.card = 4

def triples (H : Hypergraph V) (v : V) := (H.pencil v).filter fun e => e.card = 3
def quads (H : Hypergraph V) (v : V) := (H.pencil v).filter fun e => e.card = 4

theorem split_pencil {H : Hypergraph V} (sz : LegalSizes H) (v : V) :
    triples H v ∪ quads H v = H.pencil v ∧ Disjoint (triples H v) (quads H v) := by
  constructor
  · ext e
    constructor
    · intro h
      exact (mem_union.mp h).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)
    · intro he
      rcases sz e (mem_filter.mp he).1 with t|q
      · exact mem_union_left _ (mem_filter.mpr ⟨he,t⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨he,q⟩)
  · exact disjoint_left.mpr fun _ a b => by
      have h := (mem_filter.mp a).2
      have h' := (mem_filter.mp b).2
      omega

theorem degree_counts {H : Hypergraph V} (sz : LegalSizes H) (v : V) :
    H.degree v = (triples H v).card + (quads H v).card := by
  obtain ⟨both,dis⟩ := split_pencil sz v
  change (H.pencil v).card = _
  rw [← both,card_union_of_disjoint dis]

theorem pencil_weight {H : Hypergraph V} (sz : LegalSizes H) (v : V) :
    edgeSum (H.pencil v) = 6*(triples H v).card + 4*(quads H v).card := by
  obtain ⟨both,dis⟩ := split_pencil sz v
  unfold edgeSum
  rw [← both,sum_union dis,
    sum_const_nat (show ∀ e ∈ triples H v, edgeWeight e.card = 6 by
      intro e he; simp [edgeWeight,(mem_filter.mp he).2]),
    sum_const_nat (show ∀ e ∈ quads H v, edgeWeight e.card = 4 by
      intro e he; simp [edgeWeight,(mem_filter.mp he).2])]
  omega

/-- A one-point loss from a triple costs four; from a four-edge it costs two. -/
def penalty (e : Finset V) : ℕ := if e.card = 3 then 4 else 2
def atCost (H : Hypergraph V) (X : Finset V) (y : V) :=
  ∑ e ∈ (H.delete X).pencil y, penalty e

def SingleLoss (H : Hypergraph V) (X Y : Finset V) :=
  ∀ e ∈ (H.delete X).edges, (e ∩ Y).card ≤ 1

theorem single_on_edge {H : Hypergraph V} (lin : Linear H) {X Y e : Finset V}
    (he : e ∈ H.edges) (hit : ¬Disjoint e X) (inside : Y ⊆ e) : SingleLoss H X Y := by
  intro f hf
  have h := mem_filter.mp hf
  have ne : f ≠ e := fun eq => hit (eq ▸ h.2)
  exact (card_le_card (inter_subset_inter (Subset.refl f) inside)).trans (lin f h.1 e he ne)

theorem single_point (H : Hypergraph V) (X : Finset V) (y : V) : SingleLoss H X {y} := by
  intro e _
  simpa using card_le_card (inter_subset_right (s₁ := e) (s₂ := {y}))

theorem single_room {H : Hypergraph V} (sz : LegalSizes H) {X Y : Finset V}
    (s : SingleLoss H X Y) : Room H X Y := by
  intro e he
  have h := s e he
  have p := card_sdiff_add_card_inter e Y
  have size := sz e (mem_filter.mp he).1
  omega

theorem total_damage {H : Hypergraph V} (sz : LegalSizes H) {X Y : Finset V}
    (s : SingleLoss H X Y) :
    ∑ e ∈ (H.delete X).edges, damage Y e ≤ ∑ y ∈ Y, atCost H X y := by
  classical
  have each (e : Finset V) (he : e ∈ (H.delete X).edges) :
      damage Y e ≤ ∑ y ∈ Y, if y ∈ e then penalty e else 0 := by
    have f : Y.filter (fun y => y ∈ e) = e ∩ Y := by ext v; simp [and_comm]
    rw [← sum_filter,f,sum_const_nat (fun _ _ => rfl)]
    have h := s e he
    have p := card_sdiff_add_card_inter e Y
    rcases sz e (mem_filter.mp he).1 with rank|rank <;>
      unfold damage penalty edgeWeight <;> simp only [rank] <;> split_ifs <;> omega
  calc
    _ ≤ ∑ e ∈ (H.delete X).edges, ∑ y ∈ Y, if y ∈ e then penalty e else 0 :=
      sum_le_sum each
    _ = _ := by
      rw [sum_comm]
      simp only [atCost,Hypergraph.pencil,sum_filter]

theorem atCost_quads {H : Hypergraph V} {X : Finset V} {y : V}
    (four : ∀ e ∈ (H.delete X).pencil y, e.card = 4) :
    atCost H X y ≤ 2*(quads H y).card := by
  have sub : (H.delete X).pencil y ⊆ quads H y := by
    intro e he
    have ⟨he',hy⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he').1,hy⟩,four e he⟩
  unfold atCost
  rw [sum_const_nat (show ∀ e ∈ (H.delete X).pencil y, penalty e = 2 by
    intro e he; simp [penalty,four e he])]
  have h := card_le_card sub
  omega

theorem long_after_quad_losses {H : Hypergraph V} (sz : LegalSizes H) {X Y : Finset V}
    (s : SingleLoss H X Y) (four : ∀ y ∈ Y, ∀ e ∈ (H.delete X).pencil y, e.card = 4) :
    ∀ e ∈ (H.delete X).edges, 3 ≤ (e \ Y).card := by
  intro e he
  by_cases h : (e ∩ Y).Nonempty
  · obtain ⟨y,hy⟩ := h
    have ⟨ye,yY⟩ := mem_inter.mp hy
    have size := four y yY e (mem_filter.mpr ⟨he,ye⟩)
    have p := card_sdiff_add_card_inter e Y
    have d := s e he
    omega
  · have z := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
    have p := card_sdiff_add_card_inter e Y
    have base := sz e (mem_filter.mp he).1
    omega

end SparseTuran.HY.Terminal
