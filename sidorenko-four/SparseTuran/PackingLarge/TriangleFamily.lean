import SparseTuran.PackingLarge.Parts
import SparseTuran.PackingLarge.TriangleObstruction

namespace SparseTuran.PackingLarge

open Finset Matching LargeStructure
variable {V : Type*} [DecidableEq V]

theorem label_rows {F : Family V} (h : F.card = 4) :
    ∃ q : Fin 4 ↪ Finset V, univ.map q = F := by
  let e := (F.equivFinOfCardEq h).symm
  let q := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ F))
  refine ⟨q,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (e i).property
  · intro hx
    exact mem_map.mpr ⟨e.symm ⟨x,hx⟩, mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩

theorem rowCounts_full (rows : Fin 4 → Finset V) (sz : ∀ i,(rows i).card = 3)
    {S : Finset V} (allrows : ∀ i, rows i ⊆ S) : rowCounts rows S = full := by
  apply Four.ext_entry
  intro i
  simp only [rowCounts,entry_fromRows,inter_eq_left.mpr (allrows i),sz]
  fin_cases i <;> rfl

theorem Charts.full_member {B : Finset (Family V)} (ch : Charts B) (rows : Fin 4 → Finset V)
    (sz : ∀ i, (rows i).card = 3)
    (h : ∃ x ∈ ch.parts.map (project · rows), counts x = full) :
    ∃ D ∈ B, ∀ i, rows i ⊆ Matching.ground D := by
  obtain ⟨x,hx,hc⟩ := h
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
  obtain ⟨D,hD,range⟩ := ch.origin f hf
  rw [counts_project (Or.inl rfl)] at hc
  exact ⟨D,hD,range ▸ row_subset_of_full rows sz (ambient f) hc⟩

/-- In an arbitrary disjoint family of doubled triangles, four three-point
rows of point multiplicity at most two are either covered by minimum local
transversals or all lie on one triangle. All sets use the original vertices. -/
theorem triangle_family_alternative (B : Finset (Family V)) (F : Family V)
    (models : ∀ D ∈ B, CMModel D ∧ D.card = 3) (apart : B.toSet.PairwiseDisjoint ground)
    (four : F.card = 4) (three : Uniform F 3)
    (within : ∀ e ∈ F, e ⊆ B.biUnion ground)
    (cap : ∀ v ∈ B.biUnion ground, (F.filter (v ∈ ·)).card ≤ 2) :
    (∃ T : Finset V, Hits (B.biUnion id) T ∧ Hits F T ∧ T.card ≤ 2*B.card) ∨
      ∃ D ∈ B, ∀ e ∈ F, e ⊆ ground D := by
  classical
  obtain ⟨q,hq⟩ := label_rows four
  obtain ⟨ch⟩ := list_charts B models apart
  have member (i) : q i ∈ F := hq ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have sz (i) := three (q i) (member i)
  have packed := parts_packed q (fun i => (sz i).le) ch.parts ch.distinct (by
    intro f hf i
    rw [rowUse_label hq]
    apply cap
    rw [← ch.ground,chartGround_mem]
    exact ⟨f,hf,(mem_ambient _ _).mpr ⟨i,rfl⟩⟩)
  have fullc := rowCounts_full q sz (S := chartGround ch.parts) (fun i => ch.ground ▸ within _ (member i))
  by_cases yes : Realizes (ch.parts.map (project · q)) 15
  · left
    obtain ⟨T,hT,st,allrows⟩ := realizes_lift q ch.parts yes
    refine ⟨T,ch.edges ▸ hT,?_,ch.length ▸ st⟩
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_map.mp (hq.symm ▸ he)
    exact allrows i (by fin_cases i <;> decide)
  · right
    obtain ⟨pre,x,post,eq,hf,_,_⟩ := blocked_triangles packed fullc yes
    obtain ⟨D,hD,allrows⟩ := ch.full_member q sz ⟨x,by rw [eq]; simp,hf⟩
    refine ⟨D,hD,?_⟩
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_map.mp (hq.symm ▸ he)
    exact allrows i

end SparseTuran.PackingLarge
