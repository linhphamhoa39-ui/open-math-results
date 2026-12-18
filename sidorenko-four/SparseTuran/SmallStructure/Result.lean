import SparseTuran.SmallStructure.CloseMixed
import SparseTuran.PackingLarge.TriangleFamily
import SparseTuran.Reduction.Detach

namespace SparseTuran.SmallStructure
open Finset Hypergraph Matching HY
variable {V : Type*} [DecidableEq V] {H : Hypergraph V}

private theorem Grid.not_pure_triangles {s : V} (g : Grid H s) {m : ℕ} {C : Finset V}
    (bh : MixedBound V) (w : Minimal m H) (mx : Maximum H C) (hs : s ∈ C)
    (small : C.card+1=m) (pure : g.coreSlots C=∅) : False := by
  let R := H.delete C
  let B := R.triangles
  have hc := mx.reduction bh w.toWitness
  have st : CubicOrTriangle R := small_structure bh w.toWitness hc small
  have four : Uniform R.edges 4 := H.delete_uniform C w.four
  have within (e : Finset V) (he : e ∈ H.rows s) : e ⊆ B.biUnion ground := by
    intro x hx
    have rv : x ∈ R.vertices := mx.1.row_within hs he hx
    rw [st.vertex_union] at rv
    apply (mem_union.mp rv).resolve_left
    intro xc
    rw [← g.triples_image] at he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,val⟩ := g.occurrence hx
    have k : (i,j) ∈ g.coreSlots C := mem_filter.mpr ⟨mem_univ _,val ▸ xc⟩
    simp [pure] at k
  have cap (v : V) (hv : v ∈ B.biUnion ground) : ((H.rows s).filter (v ∈ ·)).card ≤ 2 := by
    obtain ⟨D,hd,vd⟩ := mem_biUnion.mp hv
    obtain ⟨iso,tri⟩ := mem_triangles.mp hd
    have deg : R.degree v=2 := degree_on_triangle iso tri vd
    have vr : v ∈ R.vertices := ground_subset iso.sub vd
    have up := degree_le_four bh w.toWitness (mem_sdiff.mp vr).1
    have count := mx.1.capacity hs v
    change R.degree v+_ ≤ _ at count
    omega
  obtain alternative := PackingLarge.triangle_family_alternative B (H.rows s)
    (fun _ h => ⟨(mem_triangles.mp h).1.model,(mem_triangles.mp h).2.counts.1⟩)
    (triangles_apart R four) ((rows_card H s).trans (mx.1.four _ hs)) (row_uniform w.four s) within cap
  rcases alternative with ⟨T,hit,allrows,tc⟩|⟨D,hd,allrows⟩
  · obtain ⟨U,_,hu,uc⟩ := R.cubic.optimal
    have uSize := small_core_tau bh w.toWitness hc small
    change R.cubic.τ=6 at uSize
    have num := small_triangle_count bh w.toWitness hc small
    change B.card+2=m at num
    have total := residual_tau bh w.toWitness hc
    change R.τ+C.card=3*m+1 at total
    have cover : Hits R.edges (U ∪ T) := by
      rw [st.edge_union]
      intro e he
      rcases mem_union.mp he with q|b
      · exact hits_mono (Subset.refl _) subset_union_left hu e q
      · exact hits_mono (Subset.refl _) subset_union_right hit e b
    have budget : (U∪T).card ≤ R.τ := by have := card_union_le U T; omega
    exact blocked bh w.toWitness mx hs cover budget (hits_mono (Subset.refl _) subset_union_right allrows)
  · obtain ⟨iso,tri⟩ := mem_triangles.mp hd
    exact w.no_full_triangle bh mx.1 hs iso tri allrows

/-- A maximum packing of size m−1 is impossible in a minimal counterexample.
The mixed inequality is the only external mathematical hypothesis here. -/
theorem no_small_packing {m : ℕ} {C : Finset V} (bh : MixedBound V) (w : Minimal m H)
    (mx : Maximum H C) (small : C.card+1=m) : False := by
  have num := small_triangle_count bh w.toWitness (mx.reduction bh w.toWitness) small
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < C.card by omega)
  let g := grid H (mx.1.four s hs) w.four
  rcases g.shapes bh w.toWitness mx hs small with empty|full|⟨a,b,ab,shape⟩
  · exact g.not_pure_triangles bh w mx hs small empty
  · exact g.not_pure_core bh w.toWitness mx hs small full
  · exact g.not_mixed bh w.toWitness mx hs small a b ab shape

end SparseTuran.SmallStructure
