import SparseTuran.HY.Middle.Charge
import SparseTuran.HY.Components
import SparseTuran.HY.Terminal.Patch

namespace SparseTuran.HY
open Finset Terminal
variable {V : Type*} [DecidableEq V]

/-- After Claims 2, 3, 7 and 8 any existing exceptional subgraph has at
least four outside edges meeting its support. -/
def FourBoundary (H : Hypergraph V) : Prop := ∀ F, Embedded H F → 4 ≤ (boundary H F).card

/-- Replace two edges by their intersection on the same carrier. -/
def mergePatch {H : Hypergraph V} {a b : Finset V} (ha : a ∈ H.edges) (hb : b ∈ H.edges)
    (nonempty : (a∩b).Nonempty) : Patch H where
  vertices := ∅
  old := {a,b}
  add := {a∩b}
  within := empty_subset _
  oldSub := insert_subset ha (singleton_subset_iff.mpr hb)
  keepSupported := by simp
  addSupported := by
    intro f hf; obtain rfl := mem_singleton.mp hf
    simpa using inter_subset_left.trans (H.contained _ ha)
  addNonempty := by intro f hf; exact mem_singleton.mp hf ▸ nonempty

theorem merge_edges {H : Hypergraph V} {a b : Finset V} (ha : a ∈ H.edges) (hb : b ∈ H.edges)
    (n : (a∩b).Nonempty) :
    (mergePatch ha hb n).graph.edges = insert (a∩b) ((H.edges.erase a).erase b) := by
  ext e
  simp [mergePatch,Patch.graph,mem_erase]
  tauto

theorem MinimalFailure.merge_cost_exact {H : Hypergraph V} (h : MinimalFailure H)
    {a b : Finset V} (ha : a ∈ H.edges) (hb : b ∈ H.edges) (ne : a ≠ b)
    (r : 2 ≤ (a∩b).card) :
    let K := (mergePatch ha hb (card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) r))).graph
    edgeWeight a.card + edgeWeight b.card < edgeWeight (a∩b).card + (2*b0 K+b1 K) := by
  have n := card_pos.mp (show 0 < (a∩b).card by omega)
  let p := mergePatch ha hb n
  have ok : Admissible p.graph := by
    apply p.admissible h.admissible
    · intro e he
      obtain rfl := mem_singleton.mp he
      exact ⟨r,(card_le_card inter_subset_left).trans (h.admissible.edge_size a ha).2⟩
    · intro v _
      change (({a∩b} : Family V).filter (v ∈ ·)).card ≤ (({a,b} : Family V).filter (v ∈ ·)).card
      by_cases hv : v ∈ a∩b
      · rw [filter_singleton,if_pos hv,card_singleton]
        exact card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_insert_self ..,(mem_inter.mp hv).1⟩⟩
      · simp [filter_singleton,hv]
  have t : H.τ ≤ p.graph.τ := by
    obtain ⟨T,_,hit,tc⟩ := p.graph.optimal
    rw [← tc]
    apply H.tau_le
    intro e he
    by_cases old : e ∈ ({a,b} : Family V)
    · have ed : a∩b ∈ p.graph.edges := mem_union_right _ (mem_singleton_self _)
      obtain ⟨x,hx,xt⟩ := hit _ ed
      rcases mem_insert.mp old with rfl|bb
      · exact ⟨x,(mem_inter.mp hx).1,xt⟩
      · exact ⟨x,mem_singleton.mp bb ▸ (mem_inter.mp hx).2,xt⟩
    · exact hit e (mem_union_left _ (mem_sdiff.mpr ⟨he,old⟩))
  change _ < _ + (2*b0 p.graph+b1 p.graph)
  by_contra! pay
  apply Patch.contradiction h p ok (k:=0) (by simpa using t)
  · simp [p,mergePatch,ne]
  · simpa [p,mergePatch,edgeSum,ne] using pay

theorem MinimalFailure.merge_cost {H : Hypergraph V} (h : MinimalFailure H) (boundary4 : FourBoundary H)
    {a b : Finset V} (ha : a ∈ H.edges) (hb : b ∈ H.edges) (ne : a ≠ b)
    (r : 2 ≤ (a∩b).card) : edgeWeight a.card + edgeWeight b.card < edgeWeight (a∩b).card+2 := by
  have n := card_pos.mp (show 0 < (a∩b).card by omega)
  let K := (mergePatch ha hb n).graph
  have corr := correction_replace_two (K:=K) n (merge_edges ha hb n) boundary4
  rw [h.b0_zero,h.b1_zero] at corr
  have cost := h.merge_cost_exact ha hb ne r
  change _ < _ + (2*b0 K+b1 K) at cost
  omega

/-- Henning–Yeo Claims 9 and 10. Two triples cannot have two common points,
and two quadruples cannot have three common points. -/
theorem MinimalFailure.no_near_equal {H : Hypergraph V} (h : MinimalFailure H) (b : FourBoundary H)
    {e f : Finset V} (he : e ∈ H.edges) (hf : f ∈ H.edges) (ne : e ≠ f)
    (width : e.card=f.card) (large : 3 ≤ e.card) : (e∩f).card+1 ≠ e.card := by
  intro count
  have r := (h.admissible.edge_size e he).2
  have cost := h.merge_cost b he hf ne (by omega)
  rcases (show e.card=3 ∨ e.card=4 by omega) with sz|sz
  · have inter : (e∩f).card=2 := by omega
    simp [← width,sz,inter,edgeWeight] at cost
  · have inter : (e∩f).card=3 := by omega
    simp [← width,sz,inter,edgeWeight] at cost

/-- An exception with no two-edge ends in a join, whose new triple and
quadruple share the selected pair. -/
theorem Bad.overlap_without_pairs {B : Hypergraph V} (bad : Bad B)
    (none : ∀ e ∈ B.edges, e.card ≠ 2) :
    ∃ a ∈ B.edges, ∃ b ∈ B.edges, a.card=3 ∧ b.card=4 ∧ (a∩b).card=2 := by
  cases bad with
  | atom h =>
    obtain ⟨e,sz,_,ed⟩ := h
    exact (none e (by simp [ed]) sz).elim
  | fork _ op =>
    exact (none _ (op.edges ▸ mem_insert_self ..) (by simp [op.distinct])).elim
  | @join P Q H e f x _ _ op =>
    have dis := op.apart.mono (P.contained _ op.left_mem) (Q.contained _ op.right_mem)
    have fresh : x ∉ e∪f := fun h => op.fresh ((union_subset_union (P.contained _ op.left_mem) (Q.contained _ op.right_mem)) h)
    have xe : x ∉ e := fun h => fresh (mem_union_left _ h)
    refine ⟨insert x e,by simp [op.edges],e∪f,by simp [op.edges],by simp [xe,op.left_size],?_,?_⟩
    · rw [card_union_of_disjoint dis,op.left_size,op.right_size]
    · have plain : insert x e ∩ (e∪f) = e := by
        ext z
        simp only [mem_inter,mem_insert,mem_union]
        constructor
        · rintro ⟨rfl|hz,h⟩
          · exact (fresh (mem_union.mpr h)).elim
          · exact hz
        · exact fun hz => ⟨Or.inr hz,Or.inl hz⟩
      rw [plain,op.left_size]

end SparseTuran.HY
