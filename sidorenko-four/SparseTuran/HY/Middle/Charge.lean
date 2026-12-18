import SparseTuran.HY.Minimal

namespace SparseTuran.HY
open Finset
variable {V : Type*} [DecidableEq V]

/-- All new or more highly weighted bad blocks pass through a fixed point.
Only one such block can occur in a vertex-disjoint packing. -/
theorem correction_one_point (H K : Hypergraph V) (v : V)
    (old : ∀ F, Embedded K F → v ∉ support F → Embedded H F ∧ credit K F ≤ credit H F) :
    2*b0 K+b1 K ≤ 2*b0 H+b1 H+2 := by
  classical
  rw [← correction_eq_weighted,← correction_eq_weighted]
  apply Finset.sup_le
  intro M hM
  obtain ⟨within,apart⟩ := mem_collections.mp hM
  let A := M.filter fun F => v ∉ support F
  let B := M.filter fun F => v ∈ support F
  have one : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro F hf G hg
    by_contra ne
    obtain ⟨mf,vf⟩ := mem_filter.mp hf
    obtain ⟨mg,vg⟩ := mem_filter.mp hg
    exact disjoint_left.mp (apart F mf G mg ne) vf vg
  have Aok : A ∈ collections H := by
    refine mem_collections.mpr ⟨?_,fun F hf G hg => apart F (mem_filter.mp hf).1 G (mem_filter.mp hg).1⟩
    intro F hf
    obtain ⟨mf,vf⟩ := mem_filter.mp hf
    exact mem_candidates.mpr (old F (mem_candidates.mp (within mf)) vf).1
  have ab : (∑ F ∈ A, credit K F) ≤ ∑ F ∈ A, credit H F :=
    sum_le_sum (fun F hf => (old F (mem_candidates.mp (within (mem_filter.mp hf).1)) (mem_filter.mp hf).2).2)
  have ub : (∑ F ∈ A, credit H F) ≤ weightedCorrection H :=
    Finset.le_sup (f:=fun N => ∑ F ∈ N, credit H F) Aok
  have bb : (∑ F ∈ B, credit K F) ≤ ∑ _F ∈ B, 2 := sum_le_sum (fun _ _ => Nat.sub_le ..)
  have all : (∑ F ∈ B, credit K F)+(∑ F ∈ A, credit K F) = ∑ F ∈ M, credit K F :=
    sum_filter_add_sum_filter_not M (fun F => v ∈ support F) _
  simp at bb
  change (∑ F ∈ M, credit K F) ≤ _
  omega

/-- When at most two old edges are removed, every surviving outside
boundary loses at most two edges. -/
theorem boundary_two_removed {H K : Hypergraph V} {a b : Finset V}
    (keep : (H.edges.erase a).erase b ⊆ K.edges) (F : Family V) :
    (boundary H F).card ≤ (boundary K F).card + 2 := by
  have sub : boundary H F ⊆ insert a (insert b (boundary K F)) := by
    intro e he
    by_cases ea : e=a
    · simp [ea]
    by_cases eb : e=b
    · simp [eb]
    obtain ⟨mem,touch⟩ := mem_filter.mp he
    obtain ⟨inH,out⟩ := mem_sdiff.mp mem
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨keep (mem_erase.mpr ⟨eb,mem_erase.mpr ⟨ea,inH⟩⟩),out⟩,touch⟩))
  have := card_le_card sub
  have := card_insert_le a (insert b (boundary K F))
  have := card_insert_le b (boundary K F)
  omega

/-- Replace two old edges by one new edge. If every old exceptional subgraph
has four outside neighbours, only a block containing the new edge can
receive positive credit. -/
theorem correction_replace_two {H K : Hypergraph V} {a b f : Finset V} (hf : f.Nonempty)
    (edit : K.edges = insert f ((H.edges.erase a).erase b))
    (four : ∀ F, Embedded H F → 4 ≤ (boundary H F).card) :
    2*b0 K+b1 K ≤ 2*b0 H+b1 H+2 := by
  obtain ⟨v,hv⟩ := hf
  apply correction_one_point H K v
  intro F emb avoid
  have nf : f ∉ F := fun mem => avoid (mem_biUnion.mpr ⟨f,mem,hv⟩)
  have sub : F ⊆ H.edges := by
    intro e he
    have inc := emb.1 he
    rw [edit] at inc
    exact mem_of_mem_erase (mem_of_mem_erase ((mem_insert.mp inc).resolve_left (fun eq => nf (eq ▸ he))))
  have old : Embedded H F := ⟨sub,emb.2⟩
  refine ⟨old,?_⟩
  have bound := boundary_two_removed (H:=H) (K:=K) (a:=a) (b:=b)
    (by rw [edit]; exact subset_insert ..) F
  have := four F old
  unfold credit
  omega

end SparseTuran.HY
