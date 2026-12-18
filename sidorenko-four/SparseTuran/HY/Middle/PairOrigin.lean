import SparseTuran.HY.Middle.Merge

namespace SparseTuran.HY
open Finset
variable {V : Type*} [DecidableEq V]

def OverlapFour (E : Family V) : Prop :=
  ∃ g ∈ E, ∃ h ∈ E, g.card=4 ∧ h.card=4 ∧ (g∩h).card=3

/-- Every surviving two-edge in a nontrivial exception is accompanied by its
two generating triples, unless a pair of quadruples overlaps in three points. -/
def PairOrigin (E : Family V) (d : Finset V) : Prop :=
  ∃ x y : V, ∃ t : Finset V, d={x,y} ∧ x≠y ∧ t.card=2 ∧ x ∉ t ∧ y ∉ t ∧
    insert x t ∈ E ∧ insert y t ∈ E

private theorem transport_origin {P H : Hypergraph V} {d : Finset V}
    (keep : ∀ g ∈ P.edges, 3 ≤ g.card → g ∈ H.edges)
    (origin : OverlapFour P.edges ∨ PairOrigin P.edges d) : OverlapFour H.edges ∨ PairOrigin H.edges d := by
  rcases origin with ⟨g,ge,f,fe,w,z,s⟩|⟨x,y,t,ht,xy,size,xt,yt,g,e⟩
  · exact Or.inl ⟨g,keep _ ge (by omega),f,keep _ fe (by omega),w,z,s⟩
  · exact Or.inr ⟨x,y,t,ht,xy,size,xt,yt,keep _ g (by simp [xt,size]),keep _ e (by simp [yt,size])⟩

omit [DecidableEq V] in
private theorem nonatom_of_two_edges {P : Hypergraph V} {d e : Finset V} (hd : d ∈ P.edges)
    (he : e ∈ P.edges) (diff : d ≠ e) : ¬ Atom P := by
  rintro ⟨a,_,_,edges⟩
  rw [edges] at hd he
  exact diff ((mem_singleton.mp hd).trans (mem_singleton.mp he).symm)

theorem Bad.pair_origin {B : Hypergraph V} (bad : Bad B) {d : Finset V} (hd : d ∈ B.edges) (sd : d.card=2) :
    Atom B ∨ OverlapFour B.edges ∨ PairOrigin B.edges d := by
  induction bad with
  | atom ha => exact Or.inl ha
  | @fork P H e x y hp op ih =>
    right
    have xe : x ∉ e := fun h => op.left_new (P.contained _ op.member h)
    have ye : y ∉ e := fun h => op.right_new (P.contained _ op.member h)
    have ea : insert x e ∈ H.edges := by simp [op.edges]
    have eb : insert y e ∈ H.edges := by simp [op.edges]
    rcases op.size with sz|sz
    · by_cases dxy : d={x,y}
      · exact Or.inr ⟨x,y,e,dxy,op.distinct,sz,xe,ye,ea,eb⟩
      · have old : d ∈ P.edges.erase e := by
          rw [op.edges] at hd
          rcases mem_insert.mp hd with h|h
          · exact (dxy h).elim
          rcases mem_insert.mp h with h|h
          · simp [h,xe,sz] at sd
          rcases mem_insert.mp h with h|h
          · simp [h,ye,sz] at sd
          · exact h
        apply transport_origin (P:=P) (H:=H) (fun g hg wide => by
          have ne : g≠e := fun eq => by rw [eq,sz] at wide; omega
          rw [op.edges]
          exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨ne,hg⟩))))
        exact (ih (mem_of_mem_erase old)).resolve_left
          (nonatom_of_two_edges (mem_of_mem_erase old) op.member (mem_erase.mp old).1)
    · have inter : (insert x e)∩(insert y e)=e := by
        ext v
        simp only [mem_inter,mem_insert]
        constructor
        · rintro ⟨rfl|h,h'⟩
          · exact h'.resolve_left op.distinct
          · exact h
        · exact fun h => ⟨Or.inr h,Or.inr h⟩
      exact Or.inl ⟨_,ea,_,eb,by simp [xe,sz],by simp [ye,sz],by rw [inter,sz]⟩
  | @join P Q H e f x bp bq op ihp ihq =>
    right
    have dis := op.apart.mono (P.contained _ op.left_mem) (Q.contained _ op.right_mem)
    have xe : x ∉ e := fun z => op.fresh (mem_union_left _ (P.contained _ op.left_mem z))
    have xf : x ∉ f := fun z => op.fresh (mem_union_right _ (Q.contained _ op.right_mem z))
    have old : d ∈ P.edges.erase e ∪ Q.edges.erase f := by
      rw [op.edges] at hd
      rcases mem_insert.mp hd with h|h
      · simp [h,card_union_of_disjoint dis,op.left_size,op.right_size] at sd
      rcases mem_insert.mp h with h|h
      · simp [h,xe,op.left_size] at sd
      rcases mem_insert.mp h with h|h
      · simp [h,xf,op.right_size] at sd
      · exact h
    have stay : P.edges.erase e ∪ Q.edges.erase f ⊆ H.edges :=
      fun _ hg => op.edges ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hg))
    rcases mem_union.mp old with l|r
    · have notAtom := nonatom_of_two_edges (mem_of_mem_erase l) op.left_mem (mem_erase.mp l).1
      apply transport_origin (P:=P) _ ((ihp (mem_of_mem_erase l)).resolve_left notAtom)
      intro g hg w
      have neq : g≠e := fun eq => by rw [eq,op.left_size] at w; omega
      exact stay (mem_union_left _ (mem_erase.mpr ⟨neq,hg⟩))
    · have notAtom := nonatom_of_two_edges (mem_of_mem_erase r) op.right_mem (mem_erase.mp r).1
      apply transport_origin (P:=Q) _ ((ihq (mem_of_mem_erase r)).resolve_left notAtom)
      intro g hg w
      have neq : g≠f := fun eq => by rw [eq,op.right_size] at w; omega
      exact stay (mem_union_right _ (mem_erase.mpr ⟨neq,hg⟩))

end SparseTuran.HY
