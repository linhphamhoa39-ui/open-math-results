import SparseTuran.HY.Ports

namespace SparseTuran.HY

open Finset
variable {V : Type*} [DecidableEq V]

/-- Each edge has two points meeting no other two-edge. In particular, a four-edge
can meet at most two pairwise disjoint two-edges. -/
def Shield (H : Hypergraph V) (e : Finset V) : Prop :=
  ∃ p ⊆ e, p.card = 2 ∧ ∀ d ∈ H.edges, d.card = 2 → d ≠ e → Disjoint p d

private theorem Fork.short_edges {P H : Hypergraph V} {e : Finset V} {x y : V}
    (op : Fork P H e x y) {d : Finset V} (hd : d ∈ H.edges) (sz : d.card = 2) :
    d = {x,y} ∨ d ∈ P.edges.erase e := by
  have nx : x ∉ e := fun z => op.left_new (P.contained _ op.member z)
  have ny : y ∉ e := fun z => op.right_new (P.contained _ op.member z)
  have lo : 2 ≤ e.card := by rcases op.size with h|h <;> omega
  simp only [op.edges,mem_insert] at hd
  rcases hd with q|rfl|rfl|old
  · exact Or.inl q
  · rw [card_insert_of_not_mem nx] at sz; omega
  · rw [card_insert_of_not_mem ny] at sz; omega
  · exact Or.inr old

private theorem Join.short_edges {P Q H : Hypergraph V} {e f : Finset V} {x : V}
    (op : Join P Q H e f x) {d : Finset V} (hd : d ∈ H.edges) (sz : d.card = 2) :
    d ∈ P.edges.erase e ∨ d ∈ Q.edges.erase f := by
  have pe := P.contained _ op.left_mem
  have qf := Q.contained _ op.right_mem
  have nx : x ∉ e := fun h => op.fresh (mem_union_left _ (pe h))
  have ny : x ∉ f := fun h => op.fresh (mem_union_right _ (qf h))
  simp only [op.edges,mem_insert,mem_union] at hd
  rcases hd with rfl|rfl|rfl|old
  · simp [card_union_of_disjoint (op.apart.mono pe qf),op.left_size,op.right_size] at sz
  · simp [nx,op.left_size] at sz
  · simp [ny,op.right_size] at sz
  · exact old

private theorem Join.lift_shield {P Q H : Hypergraph V} {e f a g : Finset V} {x : V}
    (op : Join P Q H e f x) (ga : a ∈ P.edges) (sh : Shield P a)
    (expand : a ⊆ g) (old : a = e ∨ a = g) : Shield H g := by
  obtain ⟨p,pa,sz,clear⟩ := sh
  refine ⟨p,pa.trans expand,sz,?_⟩
  intro d hd wd ng
  rcases op.short_edges hd wd with l|r
  · apply clear d (mem_of_mem_erase l) wd
    rcases old with rfl|rfl
    · exact (mem_erase.mp l).1
    · exact ng
  · exact op.apart.mono (pa.trans (P.contained _ ga)) (Q.contained _ (mem_of_mem_erase r))

theorem Bad.shield {H : Hypergraph V} (bad : Bad H) : ∀ e ∈ H.edges, Shield H e := by
  induction bad with
  | atom h =>
    obtain ⟨a,sz,_,eq⟩ := h
    intro d hd
    have ad : d = a := mem_singleton.mp (eq ▸ hd)
    subst d
    exact ⟨a,Subset.rfl,sz,fun g hg _ ne => (ne (mem_singleton.mp (eq ▸ hg))).elim⟩
  | @fork P H e x y _ op ih =>
    have fresh : Disjoint P.vertices {x,y} := by simp [op.left_new,op.right_new]
    have lift (a : Finset V) (am : a ∈ P.edges) (g : Finset V) (ag : a ⊆ g)
        (ae : a = e ∨ a = g) : Shield H g := by
      obtain ⟨p,pa,sz,clear⟩ := ih a am
      refine ⟨p,pa.trans ag,sz,?_⟩
      intro d hd wd ng
      rcases op.short_edges hd wd with rfl|old
      · exact fresh.mono_left (pa.trans (P.contained _ am))
      · apply clear d (mem_of_mem_erase old) wd
        rcases ae with rfl|rfl
        · exact (mem_erase.mp old).1
        · exact ng
    intro g hg
    simp only [op.edges,mem_insert] at hg
    rcases hg with rfl|rfl|rfl|old
    · refine ⟨{x,y},Subset.rfl,by simp [op.distinct],?_⟩
      intro d hd wd ng
      have dm := (op.short_edges hd wd).resolve_left ng
      exact fresh.symm.mono_right (P.contained _ (mem_of_mem_erase dm))
    · exact lift e op.member _ (subset_insert ..) (Or.inl rfl)
    · exact lift e op.member _ (subset_insert ..) (Or.inl rfl)
    · exact lift g (mem_of_mem_erase old) g Subset.rfl (Or.inr rfl)
  | @join P Q H e f x _ _ op ip iq =>
    intro g hg
    simp only [op.edges,mem_insert,mem_union] at hg
    rcases hg with rfl|rfl|rfl|gl|gr
    · exact op.lift_shield op.left_mem (ip e op.left_mem) subset_union_left (Or.inl rfl)
    · exact op.lift_shield op.left_mem (ip e op.left_mem) (subset_insert ..) (Or.inl rfl)
    · exact op.opposite.lift_shield op.right_mem (iq f op.right_mem) (subset_insert ..) (Or.inl rfl)
    · exact op.lift_shield (mem_of_mem_erase gl) (ip g (mem_of_mem_erase gl)) Subset.rfl (Or.inr rfl)
    · exact op.opposite.lift_shield (mem_of_mem_erase gr) (iq g (mem_of_mem_erase gr)) Subset.rfl (Or.inr rfl)

end SparseTuran.HY
