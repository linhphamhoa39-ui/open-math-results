import SparseTuran.HY.Terminal.Fan

namespace SparseTuran.HY.Terminal

open Finset

variable {V : Type*} [DecidableEq V]

/-- Three mutually intersecting arms form an actual K4 of triples on six
different points. The first three labels are the points of the middle triple. -/
theorem Fan.tetra_of_mutual {H : Hypergraph V} (f : Fan H) (lin : Linear H)
    (atMost : ∀ v ∈ H.vertices, (triples H v).card ≤ 2)
    (meet : ∀ i j, i ≠ j → (f.arm i ∩ f.arm j).Nonempty) :
    ∃ g : Fin 6 ↪ V, (∀ e ∈ tetra, e.map g ∈ H.edges) ∧
      g 0 = f.point 0 ∧ g 1 = f.point 1 ∧ g 2 = f.point 2 := by
  classical
  obtain ⟨a,ha⟩ := meet 0 1 (by decide)
  obtain ⟨b,hb⟩ := meet 0 2 (by decide)
  obtain ⟨c,hc⟩ := meet 1 2 (by decide)
  obtain ⟨a0,a1⟩ := mem_inter.mp ha
  obtain ⟨b0,b2⟩ := mem_inter.mp hb
  obtain ⟨c1,c2⟩ := mem_inter.mp hc
  have never (v : V) (v0 : v ∈ f.arm 0) (v1 : v ∈ f.arm 1) (v2 : v ∈ f.arm 2) : False := by
    have sub : univ.image f.arm ⊆ triples H v := by
      intro e he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      have vi : v ∈ f.arm i := by fin_cases i <;> assumption
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨f.arm_mem i,vi⟩,f.arm_size i⟩
    have le := (card_le_card sub).trans (atMost v (H.contained _ (f.arm_mem 0) v0))
    simp [card_image_of_injective _ (f.distinct_arms lin)] at le
  have ab : a ≠ b := fun h => never a a0 a1 (h.symm ▸ b2)
  have ac : a ≠ c := fun h => never a a0 a1 (h.symm ▸ c2)
  have bc : b ≠ c := fun h => never b b0 (h.symm ▸ c1) b2
  have off (i j : Fin 3) (ne : i ≠ j) (v : V) (vi : v ∈ f.arm i) (vj : v ∈ f.arm j)
      (k : Fin 3) : f.point k ≠ v := by
    intro eq
    have vm := eq ▸ f.in_middle k
    exact ne (f.point.injective ((f.arm_meets_middle lin i vi vm).symm.trans
      (f.arm_meets_middle lin j vj vm)))
  have na := off 0 1 (by decide) a a0 a1
  have nb := off 0 2 (by decide) b b0 b2
  have nc := off 1 2 (by decide) c c1 c2
  have an (k : Fin 3) := (na k).symm
  have bn (k : Fin 3) := (nb k).symm
  have cn (k : Fin 3) := (nc k).symm
  let G : Fin 6 → V := ![f.point 0,f.point 1,f.point 2,a,b,c]
  have gi : Function.Injective G := by
    intro i j eq
    fin_cases i <;> fin_cases j <;>
      simp [G,f.point.injective.eq_iff,na,nb,nc,an,bn,cn,
        ab,ac,bc,ab.symm,ac.symm,bc.symm] at eq ⊢
  let g : Fin 6 ↪ V := ⟨G,gi⟩
  refine ⟨g,?_,rfl,rfl,rfl⟩
  have eq0 : ({0,1,2} : Finset (Fin 6)).map g = univ.map f.point := by
    have u : (univ : Finset (Fin 3)) = {0,1,2} := by decide
    rw [u]
    simp [g,G]
  have sub_eq (T : Finset (Fin 6)) (ht : T.card = 3) (i : Fin 3)
      (sub : ∀ j ∈ T, g j ∈ f.arm i) : T.map g = f.arm i := by
    apply eq_of_subset_of_card_le _ (by rw [card_map,ht,f.arm_size])
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
    exact sub j hj
  intro e he
  simp only [tetra,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl
  · exact eq0.symm ▸ f.middle
  · rw [sub_eq {0,3,4} (by decide) 0 (by
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl
      · exact f.in_arm 0
      · exact a0
      · exact b0)]
    exact f.arm_mem 0
  · rw [sub_eq {1,3,5} (by decide) 1 (by
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl
      · exact f.in_arm 1
      · exact a1
      · exact c1)]
    exact f.arm_mem 1
  · rw [sub_eq {2,4,5} (by decide) 2 (by
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl
      · exact f.in_arm 2
      · exact b2
      · exact c2)]
    exact f.arm_mem 2

/-- The terminal structural conditions contradict minimal failure. This
argument uses the actual graph throughout and includes the case with no edges. -/
theorem terminal_impossible {H : Hypergraph V} (fail : MinimalFailure H) (lin : Linear H)
    (sz : LegalSizes H) (types : TerminalType H) : False := by
  classical
  by_cases nv : H.vertices.Nonempty
  · obtain ⟨u,hu⟩ := nv
    have us := (types u hu).1
    obtain ⟨e,he'⟩ := card_pos.mp (show 0 < (triples H u).card by omega)
    obtain ⟨pencil,three⟩ := mem_filter.mp he'
    have he := (mem_filter.mp pencil).1
    obtain ⟨f,_⟩ := fan_of_triple e he three (fun x hx => (types x (H.contained e he hx)).1)
    obtain ⟨g,present,g0,_,_⟩ := f.tetra_of_mutual lin (fun x hx => (types x hx).1.le)
      (f.mutual_of_terminal fail lin sz types)
    have v := H.contained _ f.middle (f.in_middle 0)
    have q := (types (f.point 0) v).2
    apply forbid_tetra fail lin sz (claim16 fail lin sz) g present
    exact Or.inl (card_pos.mp (by rw [g0,q]; decide))
  · have empty := not_nonempty_iff_eq_empty.mp nv
    have cover : Hits H.edges ∅ := by simpa [empty] using H.hits_vertices
    have zero := H.tau_le cover
    simp at zero
    apply fail.fails
    simp [Bound,zero]

end SparseTuran.HY.Terminal
