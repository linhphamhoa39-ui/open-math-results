import SparseTuran.HY.Terminal.SafePair

namespace SparseTuran.HY.Terminal

open Finset

variable {V : Type*} [DecidableEq V] {H : Hypergraph V}

/-- Henning–Yeo Claim 20. A triple through a quadratic point would give a
select/forbid operation whose only shortened pair has two cubic endpoints. -/
theorem claim20 (fail : MinimalFailure H) (lin : Linear H) (sz : LegalSizes H)
    (only : TwoTriples H) (partners : CubicPartners H) : ∀ x ∈ H.vertices, H.degree x = 3 := by
  intro x hx
  by_contra no
  have low : H.degree x = 2 := by
    have l := fail.minimum_degree x hx
    have h := fail.admissible.degree x hx
    omega
  have count := (only.counts sz hx low).1
  obtain ⟨e,ex⟩ := card_pos.mp (show 0 < (triples H x).card by omega)
  obtain ⟨mem,et⟩ := mem_filter.mp ex
  obtain ⟨he,xe⟩ := mem_filter.mp mem
  have pair : (e.erase x).card = 2 := by rw [card_erase_of_mem xe,et]
  obtain ⟨u,v,uv,eq⟩ := card_eq_two.mp pair
  have ue : u ∈ e.erase x := by simp [eq]
  have ve : v ∈ e.erase x := by simp [eq]
  obtain ⟨ux,ue⟩ := mem_erase.mp ue
  obtain ⟨vx,ve⟩ := mem_erase.mp ve
  obtain ⟨ut,uq⟩ := claim19 fail lin sz partners he et ux ue xe low
  obtain ⟨vt,vq⟩ := claim19 fail lin sz partners he et vx ve xe low
  have sub : ({x,v} : Finset V) ⊆ e := insert_subset_iff.mpr ⟨xe,singleton_subset_iff.mpr ve⟩
  let s := single_on_edge (X := {u}) lin he (by simpa using ue) sub
  let r := single_room sz s
  have toQuad := surviving_quad (X := {u}) sz vt
    (mem_filter.mpr ⟨mem_filter.mpr ⟨he,ve⟩,et⟩) (by simpa using ue)
  have corr := protected_pairs fail lin sz partners he ue sub (by
    intro z hz f hf d
    rcases mem_insert.mp hz with rfl|eq
    · exact low
    · obtain rfl := mem_singleton.mp eq
      have four := toQuad f hf
      omega)
  apply forbidden fail lin {u} {x,v} ((union_subset (singleton_subset_iff.mpr ue) sub).trans
    (H.contained e he)) (by simp) r corr
  have dc := total_damage sz s
  have xcost := single_other_cost he ue xe low
  have vcost := atCost_quads toQuad
  rw [vq] at vcost
  rw [sum_insert (by simpa using vx.symm),sum_singleton] at dc
  rw [lost_single,pencil_weight sz,ut,uq]
  simp [← insert_eq,ux,ux.symm,uv,uv.symm,vx,vx.symm]
  omega

end SparseTuran.HY.Terminal
