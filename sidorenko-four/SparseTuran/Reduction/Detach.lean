import SparseTuran.Reduction.Model
import SparseTuran.Reduction.Rows
import SparseTuran.Reduction.Minimal

namespace SparseTuran.Hypergraph
open Finset Matching HY LargeStructure
variable {V : Type*} [DecidableEq V]

/-- A four-uniform family of maximum degree four has no further edge touching
a subsystem with as many edges as vertices. -/
theorem dense_closed {H : Hypergraph V} (four : Uniform H.edges 4)
    (cap : ∀ x ∈ H.vertices, H.degree x ≤ 4) (S : Finset V) (F : Family V)
    (within : S ⊆ H.vertices) (sub : F ⊆ H.edges) (onS : ∀ e ∈ F, e ⊆ S)
    (balanced : F.card = S.card) {e : Finset V} (he : e ∈ H.edges) (outside : e ∉ F) :
    Disjoint e S := by
  let G : Hypergraph V := ⟨S,F,onS,fun f hf => H.nonempty f (sub hf)⟩
  have incl (x : V) : G.pencil x ⊆ H.pencil x :=
    fun f hf => mem_filter.mpr ⟨sub (mem_filter.mp hf).1,(mem_filter.mp hf).2⟩
  have ub (x : V) (hx : x ∈ S) : G.degree x ≤ 4 := (card_le_card (incl x)).trans (cap x (within hx))
  have sum : (∑ x ∈ S, G.degree x) = ∑ _x ∈ S, 4 := by
    change (∑ x ∈ G.vertices, G.degree x) = _
    rw [G.degree_sum,sum_congr rfl (fun f hf => four f (sub hf))]
    simp [G,balanced]
  apply disjoint_left.mpr
  intro x xe xs
  have eq : G.degree x = 4 := by
    by_contra ne
    have strict : (∑ x ∈ S, G.degree x) < ∑ _x ∈ S, 4 :=
      sum_lt_sum ub ⟨x,xs,lt_of_le_of_ne (ub x xs) ne⟩
    omega
  have ep : G.pencil x = H.pencil x := eq_of_subset_of_card_le (incl x)
    (show H.degree x ≤ G.degree x by rw [eq]; exact cap x (within xs))
  have wrong : e ∈ G.pencil x := ep ▸ mem_filter.mpr ⟨he,xe⟩
  exact outside (mem_filter.mp wrong).1

theorem Minimal.dense_seven (bh : HY.MixedBound V) {m : ℕ} {H : Hypergraph V}
    (w : Minimal m H) (S : Finset V) (F : Family V) (within : S ⊆ H.vertices)
    (sub : F ⊆ H.edges) (onS : ∀ e ∈ F, e ⊆ S) (sz : S.card = 7) (sf : F.card = 7)
    {T : Finset V} (hits : Hits F T) (small : T.card ≤ 3) : False := by
  have del : (H.delete S).edges = H.edges \ F := by
    ext e
    constructor
    · intro he
      obtain ⟨he,hd⟩ := mem_filter.mp he
      refine mem_sdiff.mpr ⟨he,?_⟩
      intro hf
      obtain ⟨x,hx⟩ := H.nonempty e he
      exact disjoint_left.mp hd hx (onS e hf hx)
    · intro he
      obtain ⟨he,out⟩ := mem_sdiff.mp he
      exact mem_filter.mpr ⟨he,dense_closed w.four (fun _ h => degree_le_four bh w.toWitness h)
        S F within sub onS (sf.trans sz.symm) he out⟩
  have un : H.edges = F ∪ (H.delete S).edges := by rw [del,union_sdiff_of_subset sub]
  apply w.no_seven S within sz
  · rw [del,← sf]
    exact card_sdiff_add_card_eq_card sub
  · have := tau_partition S F un hits
    omega

theorem Minimal.no_full_triangle (bh : HY.MixedBound V) {m : ℕ} {H : Hypergraph V}
    (w : Minimal m H) {C : Finset V} (pack : Packing H C) {s : V} (hs : s ∈ C)
    {D : Family V} (iso : IsolatedModel (H.delete C) D) (tri : Triangle D)
    (allrows : ∀ row ∈ H.rows s, row ⊆ ground D) : False := by
  let S := insert s (ground D)
  let F := D ∪ H.pencil s
  have within := ground_subset iso.sub
  have fresh : s ∉ ground D := fun h => (mem_sdiff.mp (within h)).2 hs
  have contained : S ⊆ H.vertices := insert_subset (pack.within hs)
    (fun _ h => (mem_sdiff.mp (within h)).1)
  have sub : F ⊆ H.edges := union_subset (fun _ h => (mem_filter.mp (iso.sub h)).1) (filter_subset _ _)
  have onS (e : Finset V) (he : e ∈ F) : e ⊆ S := by
    rcases mem_union.mp he with hd|hp
    · exact fun _ hx => mem_insert_of_mem (mem_biUnion.mpr ⟨e,hd,hx⟩)
    · intro x hx
      by_cases eq : x = s
      · exact mem_insert.mpr (Or.inl eq)
      · exact mem_insert_of_mem (allrows _ (mem_image_of_mem _ hp) (mem_erase.mpr ⟨eq,hx⟩))
  have dis : Disjoint D (H.pencil s) := by
    apply disjoint_left.mpr
    intro e hd he
    exact disjoint_left.mp (mem_filter.mp (iso.sub hd)).2 (mem_filter.mp he).2 hs
  obtain ⟨num,six⟩ := tri.counts
  have sz : S.card = 7 := by simp [S,fresh,six]
  have sf : F.card = 7 := by
    rw [show F = D ∪ H.pencil s from rfl,card_union_of_disjoint dis,num]
    have eq := pack.four _ hs
    change (H.pencil s).card = 4 at eq
    omega
  obtain ⟨T,hit,small,_⟩ := triangle_choice s iso.model num
  apply w.dense_seven bh S F contained sub onS sz sf (T:=insert s T)
  · intro e he
    rcases mem_union.mp he with hd|hp
    · obtain ⟨x,hx,ht⟩ := hit e hd
      exact ⟨x,hx,mem_insert_of_mem ht⟩
    · exact ⟨s,(mem_filter.mp hp).2,mem_insert_self ..⟩
  · have := card_insert_le s T
    omega

end SparseTuran.Hypergraph
