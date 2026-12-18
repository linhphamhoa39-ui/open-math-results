import SparseTuran.SmallStructure.MixedRows

namespace SparseTuran.SmallStructure.Grid
open Finset Hypergraph PackingSmall Matching HY LargeStructure
variable {V : Type*} [DecidableEq V] {H : Hypergraph V} {s : V} (g : Grid H s)

theorem not_mixed {m : ℕ} {C : Finset V} (bh : MixedBound V) (w : Witness m H)
    (mx : Maximum H C) (hs : s ∈ C) (small : C.card+1=m) (a b : Fin 4) (ne : a≠b)
    (shape : g.coreSlots C=row a ∪ row b) : False := by
  let R := H.delete C
  have hc := mx.reduction bh w
  have st : CubicOrTriangle R := small_structure bh w hc small
  have four : Uniform R.edges 4 := H.delete_uniform C w.four
  obtain ⟨D,hD,onD⟩ := g.mixed_block bh w mx hs small a b ne shape
  obtain ⟨iso,tri⟩ := mem_triangles.mp hD
  let L : Finset (Fin 4) := (univ.erase a).erase b
  have cardL : L.card=2 := by simp [L,card_erase_of_mem,ne.symm]
  obtain ⟨c,d,cd,rest⟩ := card_eq_two.mp cardL
  have other (i : Fin 4) (hi : i ∈ L) : i ≠ a ∧ i ≠ b :=
    ⟨(mem_erase.mp (mem_erase.mp hi).2).1,(mem_erase.mp hi).1⟩
  have ec := other c (rest ▸ mem_insert_self ..)
  have ed := other d (rest ▸ (by simp : d ∈ ({c,d} : Finset (Fin 4))))
  have ea : (g.triple c).Nonempty := card_pos.mp (by rw [g.triple_card w.four]; decide)
  obtain ⟨A,hitD,aSize,meetC,meetD⟩ := hit_two_rows four iso tri (g.triple c) (g.triple d)
    ea (g.triple_card w.four d) (onD c ec.1 ec.2) (onD d ed.1 ed.2)
  obtain ⟨U,hitQ,uSize,meetA,meetB⟩ := g.choose_core_pair bh w mx hs small a b ne shape
  obtain ⟨Z,hitZ,zSize,_⟩ := choices s (R.triangles.erase D) (fun F h => by
    have ha := mem_triangles.mp (mem_of_mem_erase h)
    exact ⟨ha.1.model,ha.2.counts.1⟩)
  let T := U ∪ A ∪ Z
  have uT : U ⊆ T := subset_union_left.trans subset_union_left
  have aT : A ⊆ T := subset_union_right.trans subset_union_left
  have zT : Z ⊆ T := subset_union_right
  have good : Hits R.edges T := by
    rw [st.edge_union]
    intro e he
    rcases mem_union.mp he with q|ht
    · exact hits_mono (Subset.refl _) uT hitQ e q
    · obtain ⟨F,hf,ef⟩ := mem_biUnion.mp ht
      by_cases eq : F=D
      · exact hits_mono (Subset.refl _) aT hitD e (eq ▸ ef)
      · exact hits_mono (Subset.refl _) zT hitZ e (mem_biUnion.mpr ⟨F,mem_erase.mpr ⟨eq,hf⟩,ef⟩)
  have size : T.card ≤ R.τ := by
    have h1 := card_union_le U A
    have h2 := card_union_le (U∪A) Z
    have erase : (R.triangles.erase D).card+1=R.triangles.card := card_erase_add_one hD
    have cnt := small_triangle_count bh w hc small
    have tau := residual_tau bh w hc
    change R.triangles.card+2=m at cnt
    change R.τ+C.card=3*m+1 at tau
    change (U ∪ A ∪ Z).card ≤ _
    omega
  apply blocked bh w mx hs good size
  rw [← g.triples_image]
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  have transfer (W : Finset V) (sub : W ⊆ T) (touched : ¬Disjoint (g.triple i) W) :
      ∃ x ∈ g.triple i, x ∈ T := by
    obtain ⟨x,xr,xw⟩ := not_disjoint_iff.mp touched
    exact ⟨x,xr,sub xw⟩
  by_cases ia : i=a
  · exact transfer U uT (ia ▸ meetA)
  by_cases ib : i=b
  · exact transfer U uT (ib ▸ meetB)
  have il : i ∈ L := mem_erase.mpr ⟨ib,mem_erase.mpr ⟨ia,mem_univ _⟩⟩
  rw [rest] at il
  rcases mem_insert.mp il with ic|id'
  · exact transfer A aT (ic ▸ meetC)
  · exact transfer A aT ((mem_singleton.mp id') ▸ meetD)

end SparseTuran.SmallStructure.Grid
