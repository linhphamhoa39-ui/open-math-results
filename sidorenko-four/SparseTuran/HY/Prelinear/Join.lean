import SparseTuran.HY.Prelinear.Overlap

namespace SparseTuran.HY.Prelinear

open Finset Terminal

variable {V : Type*} [DecidableEq V] {H : Hypergraph V}

/-- In the last join of a bad graph its two triples meet the new quadruple
in disjoint pairs. At least one of these pairs avoids any prescribed point. -/
theorem join_witness {B : Hypergraph V} (bad : Bad B)
    (none : ∀ e ∈ B.edges, e.card ≠ 2) (w : V) :
    ∃ a ∈ B.edges, ∃ b ∈ B.edges, a.card=3 ∧ b.card=4 ∧
      ∃ p : Finset V, p.card=2 ∧ p ⊆ a ∧ p ⊆ b ∧ w ∉ p := by
  cases bad with
  | atom h =>
    obtain ⟨e,ds,_,eq⟩ := h
    exact (none e (by simp [eq]) ds).elim
  | fork _ op =>
    exact (none _ (op.edges ▸ mem_insert_self ..) (by simp [op.distinct])).elim
  | @join P Q B e f x _ _ op =>
    have dis := op.apart.mono (P.contained _ op.left_mem) (Q.contained _ op.right_mem)
    have fresh : x ∉ e ∪ f := fun h => op.fresh ((union_subset_union
      (P.contained _ op.left_mem) (Q.contained _ op.right_mem)) h)
    have sizeB : (e∪f).card=4 := by rw [card_union_of_disjoint dis,op.left_size,op.right_size]
    have bB : e∪f ∈ B.edges := by simp [op.edges]
    by_cases we : w ∈ e
    · have xf : x ∉ f := fun h => fresh (mem_union_right _ h)
      exact ⟨insert x f,by simp [op.edges],e∪f,bB,by simp [xf,op.right_size],sizeB,
        f,op.right_size,subset_insert ..,subset_union_right,disjoint_left.mp dis we⟩
    · have xe : x ∉ e := fun h => fresh (mem_union_left _ h)
      exact ⟨insert x e,by simp [op.edges],e∪f,bB,by simp [xe,op.left_size],sizeB,
        e,op.left_size,subset_insert ..,subset_union_left,we⟩

/-- Replacing one point of an old quadruple with a fresh label in that edge
cannot create a bad subgraph if all remaining edges are old. -/
theorem swap_quad_no_bad (sz : LegalSizes H) (thin : MixedThin H) {K : Hypergraph V}
    {u w : V} {f : Finset V} (fh : f ∈ H.edges) (fs : f.card = 4)
    (newEdge : (insert w (f.erase u)).card = 4)
    (source : K.edges ⊆ insert (insert w (f.erase u)) H.edges) : NoBad K := by
  intro F emb
  obtain ⟨sub,B,bad,rfl,_⟩ := emb
  have all := sub.trans source
  have none (d : Finset V) (hd : d ∈ B.edges) : d.card ≠ 2 := by
    rcases mem_insert.mp (all hd) with rfl|old
    · omega
    · have ranks := sz d old
      omega
  obtain ⟨a,ha,b,hb,as,bs,p,ps,pa,pb,wp⟩ := join_witness bad none w
  have ah : a ∈ H.edges := (mem_insert.mp (all ha)).resolve_left (fun e => by rw [e] at as; omega)
  have contradicts (g : Finset V) (gh : g ∈ H.edges) (gs : g.card=4) (pg : p ⊆ g) : False := by
    have bound := thin a ah g gh as gs
    have count := card_le_card (show p ⊆ a ∩ g from fun z hz => mem_inter.mpr ⟨pa hz,pg hz⟩)
    omega
  rcases mem_insert.mp (all hb) with eq|old
  · apply contradicts f fh fs
    intro v hv
    have vb := eq ▸ pb hv
    have vf := (mem_insert.mp vb).resolve_left (fun vw => wp (vw ▸ hv))
    exact (mem_erase.mp vf).2
  · exact contradicts b old bs pb

end SparseTuran.HY.Prelinear
