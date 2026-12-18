import SparseTuran.HY.Ports

namespace SparseTuran.HY

open Finset
variable {V : Type*} [DecidableEq V]

/-- Every edge containing one point of an original pair contains both points. -/
def Entire (a e : Finset V) : Prop := Disjoint a e ∨ a ⊆ e

private lemma Entire.insert_fresh {a e : Finset V} {x : V} (h : Entire a e) (fresh : x ∉ a) :
    Entire a (insert x e) := by
  rcases h with hd|hs
  · exact Or.inl (disjoint_insert_right.mpr ⟨fresh,hd⟩)
  · exact Or.inr (hs.trans (subset_insert ..))

private theorem entire_join_left {D Q B : Hypergraph V} {a e f : Finset V} {x : V}
    (op : Join D Q B e f x) (ad : a ⊆ D.vertices)
    (old : ∀ z ∈ D.edges, Entire a z) : ∀ z ∈ B.edges, Entire a z := by
  have xf : x ∉ a := fun h => op.fresh (mem_union_left _ (ad h))
  have aq : Disjoint a Q.vertices := op.apart.mono_left ad
  have sep : Disjoint a f := aq.mono_right (Q.contained _ op.right_mem)
  intro g hg
  simp only [op.edges,mem_insert,mem_union,mem_erase] at hg
  rcases hg with rfl|rfl|rfl|⟨_,hd⟩|⟨_,hq⟩
  · rcases old e op.left_mem with d|s
    · exact Or.inl (disjoint_union_right.mpr ⟨d,sep⟩)
    · exact Or.inr (s.trans subset_union_left)
  · exact (old e op.left_mem).insert_fresh xf
  · exact Entire.insert_fresh (Or.inl sep) xf
  · exact old g hd
  · exact Or.inl (aq.mono_right (Q.contained _ hq))

theorem Rooted.twins {B : Hypergraph V} {L : Family V} (root : Rooted B L) {a : Finset V}
    (mark : a ∈ L) : ∀ e ∈ B.edges, Entire a e := by
  induction root with
  | atom sz v edges =>
    intro e he
    rw [edges,mem_singleton] at he
    rw [mem_singleton] at mark
    exact Or.inr (by rw [mark,he])
  | @fork D B L e x y rd op ih =>
    have ad := (rd.pair a mark).2
    have nx : x ∉ a := fun hz => op.left_new (ad hz)
    have ny : y ∉ a := fun hz => op.right_new (ad hz)
    intro g hg
    simp only [op.edges,mem_insert,mem_erase] at hg
    rcases hg with rfl|rfl|rfl|⟨_,hd⟩
    · exact Or.inl (by simp [nx,ny])
    · exact (ih mark e op.member).insert_fresh nx
    · exact (ih mark e op.member).insert_fresh ny
    · exact ih mark g hd
  | join rd rq op ihd ihq =>
    rcases mem_union.mp mark with q|q
    · exact entire_join_left op (rd.pair _ q).2 (ihd q)
    · exact entire_join_left op.opposite (rq.pair _ q).2 (ihq q)

end SparseTuran.HY
