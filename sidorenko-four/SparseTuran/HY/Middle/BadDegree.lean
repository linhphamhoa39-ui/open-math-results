import SparseTuran.HY.Middle.PairOrigin

namespace SparseTuran.HY
open Finset
variable {V : Type*} [DecidableEq V]

def TwoEdgesAt (E : Family V) (z : V) : Prop :=
  ∃ g ∈ E, ∃ h ∈ E, g ≠ h ∧ z ∈ g ∧ z ∈ h

private theorem old_at {P H : Hypergraph V} {e : Finset V} {z : V}
    (old : z ∈ P.vertices → Atom P ∨ TwoEdgesAt P.edges z)
    (member : e ∈ P.edges) (keep : P.edges.erase e ⊆ H.edges)
    (zv : z ∈ P.vertices) (ze : z ∉ e) : TwoEdgesAt H.edges z := by
  rcases old zv with ⟨d,ds,pv,pe⟩|⟨a,ha,b,hb,ne,za,zb⟩
  · have ed : e=d := by simpa [pe] using member
    exact (ze (ed ▸ pv ▸ zv)).elim
  · exact ⟨a,keep (mem_erase.mpr ⟨fun eq => ze (eq ▸ za),ha⟩),
      b,keep (mem_erase.mpr ⟨fun eq => ze (eq ▸ zb),hb⟩),ne,za,zb⟩

/-- The only recursive exception with a vertex on fewer than two edges is
the initial two-edge. This is the degree part of Lemma 9(x). -/
theorem Bad.atom_or_two_at {H : Hypergraph V} (bad : Bad H) {z : V} (hv : z ∈ H.vertices) :
    Atom H ∨ TwoEdgesAt H.edges z := by
  induction bad with
  | atom ha => exact Or.inl ha
  | @fork P H e x y bp op ih =>
    right
    have xe : x ∉ e := fun h => op.left_new (P.contained _ op.member h)
    have ye : y ∉ e := fun h => op.right_new (P.contained _ op.member h)
    have aa : insert x e ∈ H.edges := by simp [op.edges]
    have bb : insert y e ∈ H.edges := by simp [op.edges]
    have cc : ({x,y} : Finset V) ∈ H.edges := by simp [op.edges]
    have diff : insert x e ≠ insert y e := by
      intro eq
      have mem : x ∈ insert y e := eq ▸ mem_insert_self x e
      simp [op.distinct,xe] at mem
    have small : (insert x e).card > 2 ∧ (insert y e).card > 2 := by
      rcases op.size with h|h <;> simp [xe,ye,h]
    have pair : ({x,y} : Finset V).card=2 := by simp [op.distinct]
    rw [op.vertices] at hv
    rcases mem_insert.mp hv with rfl|h
    · exact ⟨_,aa,_,cc,(fun eq => by rw [eq,pair] at small; omega),by simp,by simp⟩
    rcases mem_insert.mp h with rfl|h
    · exact ⟨_,bb,_,cc,(fun eq => by rw [eq,pair] at small; omega),by simp,by simp⟩
    by_cases ze : z ∈ e
    · exact ⟨_,aa,_,bb,diff,mem_insert_of_mem ze,mem_insert_of_mem ze⟩
    · exact old_at ih op.member (fun _ h => op.edges ▸ mem_insert_of_mem
        (mem_insert_of_mem (mem_insert_of_mem h))) h ze
  | @join P Q H e f x hp hq op ip iq =>
    right
    have dis := op.apart.mono (P.contained _ op.left_mem) (Q.contained _ op.right_mem)
    have xe : x ∉ e := fun h => op.fresh (mem_union_left _ (P.contained _ op.left_mem h))
    have xf : x ∉ f := fun h => op.fresh (mem_union_right _ (Q.contained _ op.right_mem h))
    have aa : e∪f ∈ H.edges := by simp [op.edges]
    have bb : insert x e ∈ H.edges := by simp [op.edges]
    have cc : insert x f ∈ H.edges := by simp [op.edges]
    have weight : (e∪f).card=4 := by rw [card_union_of_disjoint dis,op.left_size,op.right_size]
    have sB : (insert x e).card=3 := by simp [xe,op.left_size]
    have sC : (insert x f).card=3 := by simp [xf,op.right_size]
    have keep : P.edges.erase e ∪ Q.edges.erase f ⊆ H.edges :=
      fun _ h => op.edges ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem h))
    rw [op.vertices] at hv
    rcases mem_insert.mp hv with eqz|h
    · subst z
      have diff : insert x e ≠ insert x f := by
        intro eq
        have ef : e=f := by simpa [xe,xf] using congrArg (fun t : Finset V => t.erase x) eq
        obtain ⟨v,hv⟩ := P.nonempty e op.left_mem
        exact disjoint_left.mp dis hv (ef ▸ hv)
      exact ⟨_,bb,_,cc,diff,by simp,by simp⟩
    rcases mem_union.mp h with left|right
    · by_cases ze : z ∈ e
      · exact ⟨_,aa,_,bb,(fun eq => by rw [eq,sB] at weight; omega),mem_union_left _ ze,mem_insert_of_mem ze⟩
      · exact old_at ip op.left_mem (fun _ h => keep (mem_union_left _ h)) left ze
    · by_cases zf : z ∈ f
      · exact ⟨_,aa,_,cc,(fun eq => by rw [eq,sC] at weight; omega),mem_union_right _ zf,mem_insert_of_mem zf⟩
      · exact old_at iq op.right_mem (fun _ h => keep (mem_union_right _ h)) right zf

end SparseTuran.HY
