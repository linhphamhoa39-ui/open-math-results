import SparseTuran.LargeStructure.Components

namespace SparseTuran.LargeStructure

open Finset Matching

variable {V : Type*} [DecidableEq V]

/-- The full decomposition on the original carrier after deleting one cubic
point, including the two isolated four-edges and the number of triangles. -/
structure AfterDeletion (G : Hypergraph V) (m : ℕ) where
  X : Finset V
  Y : Finset V
  triangles : Finset (Family V)
  xsize : X.card = 4
  ysize : Y.card = 4
  disjoint : Disjoint X Y
  apart : Disjoint (X ∪ Y) (triangles.biUnion ground)
  models : ∀ T ∈ triangles, CMModel T ∧ T.card = 3
  components : triangles.toSet.PairwiseDisjoint ground
  number : triangles.card + 1 = m
  edges : G.edges = {X,Y} ∪ triangles.biUnion id
  vertices : G.vertices = X ∪ Y ∪ triangles.biUnion ground

theorem deletion_partition (R : Hypergraph V) (m : ℕ) (u : Uniform R.edges 4)
    (nv : R.vertices.card = 6*m+3) (ne : R.edges.card = 3*m+2)
    (tau : 2*m+1 ≤ R.τ) (p : V) (hp : p ∈ R.vertices) (degree : R.degree p = 3) :
    Nonempty (AfterDeletion (R.delete {p}) m) := by
  classical
  let G := R.delete {p}
  have gn : G.vertices.card + 1 = R.vertices.card := Hypergraph.singleton_order hp
  have ge : G.edges.card + R.degree p = R.edges.card := R.singleton_size p
  have gl := R.tau_delete {p}
  rw [card_singleton] at gl
  change R.τ ≤ 1+G.τ at gl
  have ug : Uniform G.edges 4 := R.delete_uniform _ u
  have bound := cm G ug
  have eq : 6*G.τ = G.vertices.card + 2*G.edges.card := by omega
  obtain ⟨S,SE,SV,dis,models⟩ := cm_equal_partition G ug eq
  let F := S.filter (fun D => D.card = 1)
  let B := S \ F
  have fs : F ⊆ S := filter_subset _ _
  have bs : B ⊆ S := sdiff_subset
  have cover : F ∪ B = S := union_sdiff_of_subset fs
  have fb : Disjoint F B := disjoint_sdiff
  have one (D : Family V) (h : D ∈ F) : D.card = 1 ∧ (ground D).card = 4 := by
    have h1 := (mem_filter.mp h).2
    exact (model_sizes (models D (fs h))).resolve_right (by omega)
  have three (D : Family V) (h : D ∈ B) : D.card = 3 ∧ (ground D).card = 6 := by
    have ⟨ds,nf⟩ := mem_sdiff.mp h
    have not1 : D.card ≠ 1 := fun eq => nf (mem_filter.mpr ⟨ds,eq⟩)
    exact (model_sizes (models D ds)).resolve_left (by omega)
  have edgesDis : S.toSet.PairwiseDisjoint id := by
    intro C hC D hD ne
    change Disjoint C D
    rw [disjoint_left]
    intro e h1 h2
    have he : e ∈ G.edges := SE ▸ mem_biUnion.mpr ⟨C,hC,h1⟩
    obtain ⟨v,hv⟩ := G.nonempty e he
    exact disjoint_left.mp (dis hC hD ne) (mem_biUnion.mpr ⟨e,h1,hv⟩)
      (mem_biUnion.mpr ⟨e,h2,hv⟩)
  have es : G.edges.card = F.card + B.card*3 := by
    rw [← SE,card_biUnion edgesDis,← cover,sum_union fb]
    simp only [id_eq]
    rw [sum_const_nat (fun d hd => (one d hd).1),sum_const_nat (fun d hd => (three d hd).1)]
    simp
  have vs : G.vertices.card = F.card*4 + B.card*6 := by
    rw [← SV,card_biUnion dis,← cover,sum_union fb,
      sum_const_nat (fun d hd => (one d hd).2),sum_const_nat (fun d hd => (three d hd).2)]
  obtain ⟨C,D,cd,pair⟩ := card_eq_two.mp (show F.card = 2 by omega)
  have hC : C ∈ F := by simp [pair]
  have hD : D ∈ F := by simp [pair]
  obtain ⟨X,rfl,xsize⟩ := single_model (models C (fs hC)) (one C hC).1
  obtain ⟨Y,rfl,ysize⟩ := single_model (models D (fs hD)) (one D hD).1
  have gd (T : Family V) (hT : T ∈ B) (Z : Finset V) (hZ : {Z} ∈ F) :
      Disjoint Z (ground T) := by
    have neq : ({Z} : Family V) ≠ T := fun e => disjoint_left.mp fb (e ▸ hZ) hT
    simpa [ground,Function.onFun] using dis (fs hZ) (bs hT) neq
  refine ⟨⟨X,Y,B,xsize,ysize,?_,?_,fun d hd => ⟨models d (bs hd),(three d hd).1⟩,
    fun _ hx _ hy neq => dis (bs hx) (bs hy) neq,by omega,?_,?_⟩⟩
  · simpa [ground,Function.onFun] using dis (fs hC) (fs hD) cd
  · rw [disjoint_left]
    intro v hv hB
    obtain ⟨T,hT,hvT⟩ := mem_biUnion.mp hB
    rcases mem_union.mp hv with hx|hy
    · exact disjoint_left.mp (gd T hT X hC) hx hvT
    · exact disjoint_left.mp (gd T hT Y hD) hy hvT
  · rw [← SE,← cover,pair]
    ext e
    simp [mem_biUnion]
  · rw [← SV,← cover,pair]
    ext v
    simp [ground,mem_biUnion]

end SparseTuran.LargeStructure
