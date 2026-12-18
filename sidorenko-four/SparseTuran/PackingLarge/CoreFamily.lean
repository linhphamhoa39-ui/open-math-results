import SparseTuran.PackingLarge.TriangleFamily
import SparseTuran.PackingLarge.Obstruction

namespace SparseTuran.PackingLarge

open Finset Matching LargeStructure
variable {V : Type*} [DecidableEq V]

theorem core_family_alternative {R : Hypergraph V} {m : ℕ} (k : Decomposition R m) (F : Family V)
    (four : F.card = 4) (three : Uniform F 3) (within : ∀ e ∈ F, e ⊆ R.vertices)
    (cap : ∀ v ∈ R.vertices, (F.filter (v ∈ ·)).card ≤ 2)
    (special : ∀ i : Fin 9, (3 : BitVec 9).getLsbD i = true →
      (F.filter (k.label i ∈ ·)).card ≤ 1) :
    (∃ T : Finset V, Hits R.edges T ∧ Hits F T ∧ T.card ≤ 2*m+1) ∨
      ∃ D ∈ k.triangles, ∀ e ∈ F, e ⊆ ground D := by
  classical
  obtain ⟨q,hq⟩ := label_rows four
  obtain ⟨ch⟩ := list_charts k.triangles k.models k.components
  have member (i) : q i ∈ F := hq ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have sz (i) := three (q i) (member i)
  have vr : R.vertices = ambient k.label ∪ chartGround ch.parts := by rw [ch.ground,ambient,map_eq_image,k.vertices]
  have apart : Disjoint (ambient k.label) (chartGround ch.parts) := by
    rw [ch.ground,ambient,map_eq_image]
    exact k.disjoint
  have head := project_capacity q k.label 3 (by
    intro i
    rw [rowUse_label hq]
    exact cap _ (vr ▸ mem_union_left _ ((mem_ambient _ _).mpr ⟨i,rfl⟩))) (by
    intro i hi
    rw [rowUse_label hq]
    exact special i hi)
  have packed := parts_packed q (fun i => (sz i).le) ch.parts ch.distinct (by
    intro f hf i
    rw [rowUse_label hq]
    apply cap
    rw [vr]
    exact mem_union_right _ ((chartGround_mem _ _).mpr ⟨f,hf,(mem_ambient _ _).mpr ⟨i,rfl⟩⟩))
  have hc := counts_project (Or.inr rfl) k.label q
  have total := rowCounts_full q sz (fun i => within _ (member i))
  rw [vr,rowCounts_union q _ _ apart,← hc] at total
  have hs := hc.symm ▸ bounded_rowCounts q (fun i => (sz i).le) (ambient k.label)
  by_cases yes : ∃ t ∈ coreTrans, Realizes (ch.parts.map (project · q)) (needed t (project k.label q))
  · left
    obtain ⟨t,ht,h⟩ := yes
    obtain ⟨T,hit,bound,allrows⟩ := lift_with_core q k.label ch.parts ht h
    have he : R.edges = chartFamily k.label coreEdges ∪ chartEdges ch.parts := by
      rw [ch.edges,k.edges,coreFamily_chart]
    refine ⟨T,he.symm ▸ hit,?_,?_⟩
    · intro e he
      obtain ⟨i,_,rfl⟩ := mem_map.mp (hq.symm ▸ he)
      exact allrows i
    · have num := k.number
      rw [ch.length] at bound
      omega
  · right
    obtain ⟨_,pre,x,post,eq,hf,_,_⟩ := blocked_star _ packed head hs (remain_of_full _ _ total) yes
    obtain ⟨D,hD,allrows⟩ := ch.full_member q sz ⟨x,by rw [eq]; simp,hf⟩
    refine ⟨D,hD,?_⟩
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_map.mp (hq.symm ▸ he)
    exact allrows i

end SparseTuran.PackingLarge
