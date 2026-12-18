import SparseTuran.HY.Terminal.Linear

namespace SparseTuran.HY.Terminal

open Finset

variable {V : Type*} [DecidableEq V]

def edgeSum (E : Family V) := ∑ e ∈ E, edgeWeight e.card

/-- Removing a specified set of vertices and replacing a specified family of
edges.  The support fields are precisely the data needed for an actual graph. -/
structure Patch (H : Hypergraph V) where
  vertices : Finset V
  old : Family V
  add : Family V
  within : vertices ⊆ H.vertices
  oldSub : old ⊆ H.edges
  keepSupported : ∀ e ∈ H.edges \ old, Disjoint e vertices
  addSupported : ∀ e ∈ add, e ⊆ H.vertices \ vertices
  addNonempty : ∀ e ∈ add, e.Nonempty

def Patch.graph {H : Hypergraph V} (p : Patch H) : Hypergraph V where
  vertices := H.vertices \ p.vertices
  edges := (H.edges \ p.old) ∪ p.add
  contained := by
    intro e he
    rcases mem_union.mp he with k|a
    · intro v hv
      exact mem_sdiff.mpr ⟨H.contained e (mem_sdiff.mp k).1 hv,disjoint_left.mp (p.keepSupported e k) hv⟩
    · exact p.addSupported e a
  nonempty := by
    intro e he
    rcases mem_union.mp he with k|a
    · exact H.nonempty e (mem_sdiff.mp k).1
    · exact p.addNonempty e a

theorem Patch.vertex_count {H : Hypergraph V} (p : Patch H) :
    p.graph.vertices.card + p.vertices.card = H.vertices.card := by
  change (H.vertices \ p.vertices).card + _ = _
  exact card_sdiff_add_card_eq_card p.within

theorem Patch.edge_count {H : Hypergraph V} (p : Patch H) :
    p.graph.edges.card + p.old.card ≤ H.edges.card + p.add.card := by
  have h := card_union_le (H.edges \ p.old) p.add
  have e := card_sdiff_add_card_eq_card p.oldSub
  change ((H.edges \ p.old) ∪ p.add).card + _ ≤ _
  omega

theorem Patch.admissible {H : Hypergraph V} (p : Patch H) (ok : Admissible H)
    (width : ∀ e ∈ p.add, 2 ≤ e.card ∧ e.card ≤ 4)
    (inc : ∀ v ∈ p.graph.vertices, (p.add.filter (v ∈ ·)).card ≤ (p.old.filter (v ∈ ·)).card) :
    Admissible p.graph := by
  refine ⟨?_,?_⟩
  · intro e he
    rcases mem_union.mp he with h|h
    · exact ok.edge_size e (mem_sdiff.mp h).1
    · exact width e h
  · intro v hv
    have i := inc v hv
    have h := ok.degree v (mem_sdiff.mp hv).1
    have eq : H.pencil v = ((H.edges \ p.old).filter (v ∈ ·)) ∪ p.old.filter (v ∈ ·) := by
      ext e
      simp [Hypergraph.pencil]
      by_cases he : e ∈ p.old
      · simp [he,p.oldSub he]
      · simp [he]
    have dis : Disjoint ((H.edges \ p.old).filter (v ∈ ·)) (p.old.filter (v ∈ ·)) :=
      disjoint_left.mpr fun _ a b => (mem_sdiff.mp (mem_filter.mp a).1).2 (mem_filter.mp b).1
    change (H.pencil v).card ≤ 3 at h
    rw [eq,card_union_of_disjoint dis] at h
    change (((H.edges \ p.old) ∪ p.add).filter (v ∈ ·)).card ≤ 3
    rw [filter_union]
    have count := card_union_le ((H.edges \ p.old).filter (v ∈ ·)) (p.add.filter (v ∈ ·))
    omega

/-- A local transversal on the replaced edges extends every optimum of the
patched graph to the old graph. -/
theorem Patch.lift {H : Hypergraph V} (p : Patch H) {k : ℕ}
    (localLift : ∀ T, Hits p.add T → ∃ S : Finset V, S.card ≤ k ∧ Hits p.old (T∪S)) :
    H.τ ≤ p.graph.τ + k := by
  obtain ⟨T,_,hT,ht⟩ := p.graph.optimal
  obtain ⟨S,sc,hS⟩ := localLift T (fun e he => hT e (mem_union_right _ he))
  have hit : Hits H.edges (T∪S) := by
    intro e he
    by_cases old : e ∈ p.old
    · exact hS e old
    obtain ⟨v,hve,vT⟩ := hT e (mem_union_left _ (mem_sdiff.mpr ⟨he,old⟩))
    exact ⟨v,hve,mem_union_left _ vT⟩
  have upper := (H.tau_le hit).trans (card_union_le T S)
  omega

theorem Patch.weight_bound {H : Hypergraph V} (p : Patch H) :
    weight p.graph + 6*p.vertices.card + edgeSum p.old ≤ weight H + edgeSum p.add := by
  have e : H.edges \ p.old ∪ p.old = H.edges := sdiff_union_of_subset p.oldSub
  have d : Disjoint (H.edges \ p.old) p.old := disjoint_sdiff.symm
  have weights := sum_union_inter (s₁ := H.edges \ p.old) (s₂ := p.add) (f := fun e => edgeWeight e.card)
  have ve := p.vertex_count
  have sum : edgeSum (H.edges \ p.old) + edgeSum p.old = edgeSum H.edges := by
    unfold edgeSum
    rw [← sum_union d,e]
  change 6*p.graph.vertices.card + edgeSum ((H.edges \ p.old)∪p.add) +
    6*p.vertices.card + edgeSum p.old ≤ 6*H.vertices.card + edgeSum H.edges + edgeSum p.add
  unfold edgeSum at *
  omega

theorem Patch.contradiction {H : Hypergraph V} (h : MinimalFailure H) (p : Patch H)
    (ok : Admissible p.graph) {k : ℕ} (lift : H.τ ≤ p.graph.τ + k)
    (small : p.add.card < p.old.card + p.vertices.card)
    (pay : 24*k + edgeSum p.add + (2*b0 p.graph + b1 p.graph) ≤
      6*p.vertices.card + edgeSum p.old) : False := by
  have e := p.edge_count
  have v := p.vertex_count
  have sm : size p.graph < size H := by unfold size; omega
  have bad := h.insufficient ok sm lift
  have w := p.weight_bound
  unfold phi at bad
  omega

/-- When each contributing exception uses a designated new edge, disjoint
exceptions can be injected into the set of new edges. -/
theorem correction_at_most {H : Hypergraph V} (K : Family V)
    (touch : ∀ F, Embedded H F → (F∩K).Nonempty) : 2*b0 H + b1 H ≤ 2*K.card := by
  classical
  rw [← correction_eq_weighted]
  apply Finset.sup_le
  intro M hM
  obtain ⟨sub,apart⟩ := mem_collections.mp hM
  have hit (F : M) := touch F.val (mem_candidates.mp (sub F.property))
  let choose (F : M) : K := ⟨(hit F).choose, (mem_inter.mp (hit F).choose_spec).2⟩
  have support' (F : M) : (choose F).val ∈ F.val := (mem_inter.mp (hit F).choose_spec).1
  have inj : Function.Injective choose := by
    intro F G eq
    apply Subtype.ext
    by_contra different
    have e := support' F
    have he := (mem_candidates.mp (sub F.property)).1 e
    obtain ⟨v,hv⟩ := H.nonempty _ he
    have eq' : (choose F).val = (choose G).val := congrArg Subtype.val eq
    exact disjoint_left.mp (apart _ F.property _ G.property different)
      (mem_biUnion.mpr ⟨_,e,hv⟩)
      (mem_biUnion.mpr ⟨_,support' G,eq' ▸ hv⟩)
  have count := card_le_card_of_injective (f:=choose) inj
  have cost := sum_le_sum (s := M) (fun F _ => show credit H F ≤ 2 by unfold credit; omega)
  simp at cost
  omega

end SparseTuran.HY.Terminal
