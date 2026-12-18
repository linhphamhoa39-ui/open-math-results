import SparseTuran.HY.Substitution
import SparseTuran.HY.Twins

namespace SparseTuran.HY

open Finset
variable {V : Type*} [DecidableEq V]

/-- A bad block attached to the rest of the hypergraph only at its original pair.
No outside edge is itself the attaching pair. -/
structure PairAttachment (H B : Hypergraph V) (a : Finset V) : Prop where
  rooted : ∃ L, Rooted B L ∧ a ∈ L
  sub : B.edges ⊆ H.edges
  meet : ∀ e ∈ H.edges \ B.edges, e ∩ B.vertices ⊆ a
  absent : a ∉ H.edges \ B.edges

namespace PairAttachment

variable {H B : Hypergraph V} {a : Finset V} (h : PairAttachment H B a)
include h

theorem bad : Bad B := by obtain ⟨_,r,_⟩ := h.rooted; exact r.bad
theorem pair : a.card = 2 ∧ a ⊆ B.vertices := by obtain ⟨_,r,q⟩ := h.rooted; exact r.pair a q
theorem vertices_sub : B.vertices ⊆ H.vertices := h.bad.full_support ▸ support_within h.sub

/-- The bad block is replaced by its single attaching edge. -/
def contract : Hypergraph V where
  vertices := (H.vertices \ B.vertices) ∪ a
  edges := insert a (H.edges \ B.edges)
  contained := by
    intro e he z ze
    rcases mem_insert.mp he with eq|out
    · exact mem_union_right _ (eq ▸ ze)
    · by_cases zb : z ∈ B.vertices
      · exact mem_union_right _ (h.meet e out (mem_inter.mpr ⟨ze,zb⟩))
      · exact mem_union_left _ (mem_sdiff.mpr ⟨H.contained _ (mem_sdiff.mp out).1 ze,zb⟩)
  nonempty := by
    intro e he
    rcases mem_insert.mp he with eq|out
    · exact eq ▸ card_pos.mp (by have z := h.pair.1; omega)
    · exact H.nonempty _ (mem_sdiff.mp out).1

theorem intersection : h.contract.vertices ∩ B.vertices = a := by
  ext z
  simp only [contract,mem_inter,mem_union,mem_sdiff]
  constructor
  · tauto
  · intro za
    exact ⟨Or.inr za,h.pair.2 za⟩

theorem points_count : h.contract.vertices.card + B.vertices.card = H.vertices.card + 2 := by
  have dis : Disjoint (H.vertices \ B.vertices) a :=
    disjoint_left.mpr fun _ hz ha => (mem_sdiff.mp hz).2 (h.pair.2 ha)
  change ((H.vertices \ B.vertices) ∪ a).card + _ = _
  rw [card_union_of_disjoint dis,h.pair.1]
  have eq := card_sdiff_add_card_eq_card h.vertices_sub
  omega

theorem edges_count : h.contract.edges.card + B.edges.card = H.edges.card + 1 := by
  change (insert a (H.edges \ B.edges)).card + _ = _
  rw [card_insert_of_not_mem h.absent]
  have eq := card_sdiff_add_card_eq_card h.sub
  omega

theorem admissible (ok : Admissible H) : Admissible h.contract := by
  refine ⟨?_,?_⟩
  · intro e he
    rcases mem_insert.mp he with rfl|out
    · have sz := h.pair.1; omega
    · exact ok.edge_size _ (mem_sdiff.mp out).1
  · intro x hx
    have xv : x ∈ H.vertices := by
      rcases mem_union.mp hx with o|p
      · exact (mem_sdiff.mp o).1
      · exact h.vertices_sub (h.pair.2 p)
    apply le_trans _ (ok.degree _ xv)
    let O := (H.edges \ B.edges).filter (x ∈ ·)
    have sub : O ⊆ H.pencil x := fun _ hz =>
      mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩
    by_cases p : x ∈ a
    · obtain ⟨d,db,xd⟩ := h.bad.on_edge _ (h.pair.2 p)
      have dn : d ∉ O := fun c => (mem_sdiff.mp (mem_filter.mp c).1).2 db
      have sd : insert d O ⊆ H.pencil x := insert_subset (mem_filter.mpr ⟨h.sub db,xd⟩) sub
      have bound := card_le_card sd
      rw [card_insert_of_not_mem dn] at bound
      change ((insert a (H.edges \ B.edges)).filter (x ∈ ·)).card ≤ _
      rw [filter_insert,if_pos p]
      change (insert a O).card ≤ H.degree x
      rw [card_insert_of_not_mem (show a ∉ O from fun c => h.absent (mem_filter.mp c).1)]
      exact bound
    · change ((insert a (H.edges \ B.edges)).filter (x ∈ ·)).card ≤ _
      simpa only [filter_insert,p,if_false] using card_le_card sub

theorem tau_lift : H.τ + 1 ≤ h.contract.τ + B.τ := by
  obtain ⟨U,_,hu,sz⟩ := h.contract.optimal
  obtain ⟨z,za,zu⟩ := hu a (mem_insert_self ..)
  obtain ⟨T,ht,tc,zt'⟩ := h.bad.fits_single (h.pair.2 za)
  have hit : Hits H.edges (U ∪ T) := by
    intro e he
    by_cases b : e ∈ B.edges
    · obtain ⟨v,ve,vt⟩ := ht e b
      exact ⟨v,ve,mem_union_right _ vt⟩
    · obtain ⟨v,ve,vu⟩ := hu e (mem_insert_of_mem (mem_sdiff.mpr ⟨he,b⟩))
      exact ⟨v,ve,mem_union_left _ vu⟩
  have ub := H.tau_le hit
  have cm := card_union_add_card_inter U T
  have pos : 0 < (U ∩ T).card := card_pos.mpr ⟨z,mem_inter.mpr ⟨zu,zt' (mem_singleton_self z)⟩⟩
  omega

theorem weights : weight H + 22 = weight h.contract + weight B := by
  have count := h.points_count
  have sum := sum_sdiff h.sub (f := fun e : Finset V => edgeWeight e.card)
  unfold weight
  change _ = 6 * h.contract.vertices.card + (∑ e ∈ insert a (H.edges \ B.edges), _) + _
  rw [sum_insert h.absent,h.pair.1]
  simp only [edgeWeight,if_pos,reduceCtorEq] at *
  omega

end PairAttachment
end SparseTuran.HY
