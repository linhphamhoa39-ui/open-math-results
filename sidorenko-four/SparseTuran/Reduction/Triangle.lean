import SparseTuran.Reduction.Shrink
import SparseTuran.Matching.Partition

namespace SparseTuran
open Finset Hypergraph Matching
variable {V : Type*} [DecidableEq V]

namespace HY

def inflate (x : V) (e : Finset V) := if e.card = 3 then insert x e else e

theorem inflate_erase {x : V} {e : Finset V} (he : e.card = 4) : inflate x (e.erase x) = e := by
  by_cases hx : x ∈ e
  · have three : (e.erase x).card = 3 := by have := card_erase_add_one hx; omega
    simp [inflate,three,insert_erase hx]
  · simp [inflate,erase_eq_of_not_mem hx,he]

theorem inflate_subset {x : V} (e : Finset V) : inflate x e ⊆ insert x e := by
  unfold inflate
  split_ifs
  · rfl
  · exact subset_insert _ _

/-- A doubled triangle uses the three pairwise unions of disjoint pairs. -/
def Triangle (D : Family V) : Prop :=
  ∃ (A B C : Finset V), A.card = 2 ∧ B.card = 2 ∧ C.card = 2 ∧
    Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ D = {A ∪ B,A ∪ C,B ∪ C}

theorem Triangle.model {D : Family V} (h : Triangle D) : CMModel D := by
  obtain ⟨A,B,C,sa,sb,sc,ab,ac,bc,rfl⟩ := h
  exact CMModel.triangle A B C sa sb sc ab ac bc

theorem boundary_zero {H : Hypergraph V} {F : Family V} (h : (boundary H F).card = 0)
    {e : Finset V} (he : e ∈ H.edges) (hne : e ∉ F) : Disjoint e (support F) := by
  by_contra hn
  have hm : e ∈ boundary H F := mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,hne⟩,hn⟩
  rw [card_eq_zero.mp h] at hm
  simp at hm

/-- Reinserting a degree-two point at equality restores a separated doubled
triangle on the original labels. -/
theorem triangle_at_equality (bh : MixedBound V) {H : Hypergraph V} (u : Uniform H.edges 4)
    (sub : H.Subcubic) (eq : 12*H.τ = 3*H.vertices.card+2*H.edges.card)
    {x : V} (hx : x ∈ H.vertices) (hd : H.degree x = 2) :
    ∃ D : Family V, IsolatedModel H D ∧ Triangle D ∧ x ∈ ground D := by
  let J := H.shrink x (room_four u)
  obtain ⟨F,hF⟩ := isolated_block bh u sub eq hx hd
  obtain ⟨inc,⟨B,bad,hbe,hbv⟩,bound⟩ := mem_blocks.mp hF
  have incB : B.edges ⊆ J.edges := hbe ▸ inc
  have tri : (Short J 3).card ≤ 2 := by rw [triple_count_shrink x u,hd]
  obtain ⟨short,join⟩ := bad_uses_triples bad incB (pairs_shrink x u) tri
  obtain ⟨a,b,y,sa,sb,ab,ny,hv,edges⟩ := join.shape
  have ex (e : Finset V) (he : e ∈ B.edges) : x ∉ e := by
    obtain ⟨f,_,rfl⟩ := mem_image.mp (incB he)
    simp
  have plain : a ∪ b ∈ B.edges := by rw [edges]; simp
  have ea : insert y a ∈ B.edges := by rw [edges]; simp
  have eb : insert y b ∈ B.edges := by rw [edges]; simp
  have xfresh : x ∉ a ∪ b := ex _ plain
  have xy : x ≠ y := fun h => ex _ ea (h ▸ mem_insert_self ..)
  have ya : y ∉ a := fun h => ny (mem_union_left _ h)
  have yb : y ∉ b := fun h => ny (mem_union_right _ h)
  let D := B.edges.image (inflate x)
  have restored : D ⊆ H.edges := by
    intro f hf
    obtain ⟨e,he,rfl⟩ := mem_image.mp hf
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (incB he)
    rwa [inflate_erase (u p hp)]
  have tr : Triangle D := by
    let c : Finset V := {x,y}
    have ac : Disjoint a c := by
      apply disjoint_left.mpr
      intro z hz hc
      rcases (show z=x ∨ z=y by simpa [c] using hc) with rfl|rfl
      · exact xfresh (mem_union_left _ hz)
      · exact ya hz
    have bc : Disjoint b c := by
      apply disjoint_left.mpr
      intro z hz hc
      rcases (show z=x ∨ z=y by simpa [c] using hc) with rfl|rfl
      · exact xfresh (mem_union_right _ hz)
      · exact yb hz
    refine ⟨a,b,c,sa,sb,by simp [c,xy],ab,ac,bc,?_⟩
    have p : (a ∪ b).card = 4 := by rw [card_union_of_disjoint ab,sa,sb]
    have A : a ∪ c = insert x (insert y a) := by ext z; simp [c]; tauto
    have B' : b ∪ c = insert x (insert y b) := by ext z; simp [c]; tauto
    simp [D,edges,inflate,p,ya,yb,sa,sb,A,B']
  have xhit : x ∈ ground D := by
    apply mem_biUnion.mpr
    refine ⟨inflate x (insert y a),mem_image_of_mem _ ea,?_⟩
    simp [inflate,ya,sa]
  refine ⟨D,⟨tr.model,restored,?_⟩,tr,xhit⟩
  intro f hf outside
  have small : f.erase x ∈ J.edges := mem_image_of_mem _ hf
  have extB : f.erase x ∉ B.edges := by
    intro he
    apply outside
    exact inflate_erase (x:=x) (u f hf) ▸ mem_image_of_mem (inflate x) he
  have xf : x ∉ f := by
    intro hxf
    have size : (f.erase x).card = 3 := by have := card_erase_add_one hxf; have := u f hf; omega
    have hs : f.erase x ∈ Short B 3 := short ▸ mem_filter.mpr ⟨small,size⟩
    exact extB (mem_filter.mp hs).1
  have sep := boundary_zero bound small (hbe ▸ extB)
  rw [erase_eq_of_not_mem xf] at sep
  apply disjoint_left.mpr
  intro z hz hzd
  obtain ⟨e,he,hze⟩ := mem_biUnion.mp hzd
  obtain ⟨g,hg,rfl⟩ := mem_image.mp he
  rcases mem_insert.mp (inflate_subset g hze) with rfl|hzg
  · exact xf hz
  · exact disjoint_left.mp sep hz (mem_biUnion.mpr ⟨g,hbe ▸ hg,hzg⟩)

end HY
end SparseTuran
