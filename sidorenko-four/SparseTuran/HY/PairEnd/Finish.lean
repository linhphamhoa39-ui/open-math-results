import SparseTuran.HY.PairEnd.Side
import SparseTuran.HY.PairEnd.Opposite

namespace SparseTuran.HY.PairEnd

open Finset Terminal
variable {V : Type*} [DecidableEq V] {H : Hypergraph V}

private theorem touched (s : PairEnd H) (e : Finset V) (he : e ∈ ({s.a,s.b} : Family V)) :
    ¬Disjoint e (s.D 0) ∧ ¬Disjoint e (s.D 1) := by
  rcases mem_insert.mp he with rfl|he
  · exact ⟨fun d => s.left 0 d.symm,fun d => s.left 1 d.symm⟩
  · obtain rfl := mem_singleton.mp he
    exact ⟨fun d => s.right 0 d.symm,fun d => s.right 1 d.symm⟩

private theorem same_side (s : PairEnd H) (fail : MinimalFailure H) (l : Side s 0) (r : Side s 1)
    (same : ∀ e∈({s.a,s.b} : Family V), (l.high∈e ∧ r.high∈e) ∨ (l.low∈e ∧ r.low∈e)) : False := by
  apply switch_impossible (H:=H) fail l.diff r.diff
    (by rw [l.points,r.points]; exact s.apart) (l.points.symm ▸ s.edge 0) (r.points.symm ▸ s.edge 1)
    s.a_mem s.b_mem s.a_size s.b_size s.ab
  · rw [l.points,r.points]
    intro e he
    have mem := l.sparse he
    simp only [mem_insert,mem_singleton] at mem ⊢
    tauto
  · rw [l.points,r.points]
    exact r.sparse.trans (subset_insert ..)
  · intro e he
    rw [l.points,r.points]
    exact s.touched e he
  · intro e he
    rcases same e he with ⟨ll,rr⟩|⟨ll,rr⟩
    · exact ⟨Or.inl ll,Or.inl rr⟩
    · exact ⟨Or.inr rr,Or.inr ll⟩

private theorem opposite_side (s : PairEnd H) (fail : MinimalFailure H) (l : Side s 0) (r : Side s 1)
    (opp : ∀ e∈({s.a,s.b} : Family V), l.high∈e ∨ r.high∈e) : False := by
  let T : Finset V := {l.high,r.high}
  apply opposite_impossible (T:=T) fail (s.edge 0) (s.edge 1) (s.two 0) (s.two 1)
    s.apart s.a_mem s.b_mem s.a_size s.b_size s.ab s.touched _ (by
    exact (card_insert_le l.high {r.high}).trans (by simp))
  intro e he
  obtain ⟨eh,out⟩ := mem_sdiff.mp he
  have hit : ¬Disjoint e (s.D 0 ∪ s.D 1) := fun d => out (mem_filter.mpr ⟨eh,d⟩)
  obtain ⟨v,ve,vm⟩ := not_disjoint_iff.mp hit
  have solve (h : l.high∈e ∨ r.high∈e) : ∃ z∈e, z∈T :=
    h.elim (fun m => ⟨l.high,m,by simp [T]⟩) (fun m => ⟨r.high,m,by simp [T]⟩)
  have each (i : Fin 2) (k : Side s i) (on : k.high ∈ T) (inside : v∈s.D i) :
      ∃ z∈e, z∈T := by
    rw [←k.points] at inside
    rcases mem_insert.mp inside with atL|atH
    · have mem := k.sparse (mem_filter.mpr ⟨eh,atL ▸ ve⟩)
      rcases mem_insert.mp mem with ed|left
      · exact ⟨k.high,ed.symm ▸ k.points ▸ (by simp : k.high ∈ ({k.low,k.high} : Finset V)),on⟩
      · exact solve (opp e left)
    · exact ⟨k.high,(mem_singleton.mp atH) ▸ ve,on⟩
  exact (mem_union.mp vm).elim (each 0 l (by simp [T])) (each 1 r (by simp [T]))

/-- Second half of Claim 8. The two pairs force one of the three forbidden
local reductions. All edges and vertices retain their original labels. -/
theorem impossible (s : PairEnd H) (fail : MinimalFailure H) : False := by
  obtain ⟨l⟩ := s.side fail 0
  obtain ⟨r⟩ := s.side fail 1
  rcases l.orientation with ⟨lA,lB⟩|⟨lB,lA⟩ <;> rcases r.orientation with ⟨rA,rB⟩|⟨rB,rA⟩
  · apply s.same_side fail l r
    intro e he
    rcases mem_insert.mp he with eq|eq
    · exact eq.symm ▸ Or.inl ⟨lA,rA⟩
    · exact (mem_singleton.mp eq).symm ▸ Or.inr ⟨lB,rB⟩
  · apply s.opposite_side fail l r
    intro e he
    rcases mem_insert.mp he with eq|eq
    · exact eq.symm ▸ Or.inl lA
    · exact (mem_singleton.mp eq).symm ▸ Or.inr rB
  · apply s.opposite_side fail l r
    intro e he
    rcases mem_insert.mp he with eq|eq
    · exact eq.symm ▸ Or.inr rA
    · exact (mem_singleton.mp eq).symm ▸ Or.inl lB
  · apply s.same_side fail l r
    intro e he
    rcases mem_insert.mp he with eq|eq
    · exact eq.symm ▸ Or.inr ⟨lA,rA⟩
    · exact (mem_singleton.mp eq).symm ▸ Or.inl ⟨lB,rB⟩

end SparseTuran.HY.PairEnd
