import SparseTuran.HY.Terminal.Wedge
import SparseTuran.HY.Terminal.DoubleLoss

namespace SparseTuran.HY.Terminal

open Finset

variable {V : Type*} [DecidableEq V]

/-- The points are edges of a K4 on the four triple-nodes. The two selected
points form an ordinary perfect matching of the K4. -/
def tetra : Family (Fin 6) := {{0,1,2},{0,3,4},{1,3,5},{2,4,5}}
def picked : Finset (Fin 6) := {0,5}
def forbiddenFour : Finset (Fin 6) := {1,2,3,4}

theorem triples_le_two {H : Hypergraph V} (adm : Admissible H) (sz : LegalSizes H)
    (mixed : Mixed H) (x : V) (hx : x ∈ H.vertices) : (triples H x).card ≤ 2 := by
  have total := degree_counts sz x
  have max := adm.degree x hx
  by_cases cubic : H.degree x = 3
  · have q := card_pos.mpr (mixed x hx cubic).2
    omega
  · omega

private theorem map_family (f : Fin 6 ↪ V) (S : Family (Fin 6)) :
    (S.image (fun e => e.map f)).card = S.card :=
  card_image_of_injective _ (fun _ _ h => Finset.map_injective f h)

theorem forbid_tetra {H : Hypergraph V} (fail : MinimalFailure H) (lin : Linear H)
    (sz : LegalSizes H) (mixed : Mixed H) (f : Fin 6 ↪ V)
    (present : ∀ e ∈ tetra, e.map f ∈ H.edges)
    (extra : (quads H (f 0)).Nonempty ∨
      ((quads H (f 1)).card = 0 ∧ (quads H (f 2)).card = 0)) : False := by
  classical
  let X := picked.map f
  let Y := forbiddenFour.map f
  let F := tetra.image (fun e => e.map f)
  have base : ∀ e ∈ tetra, e.card = 3 := by decide
  have nF : F.card = 4 := (map_family f tetra).trans (by decide)
  have each (i : Fin 6) : (tetra.filter (fun e => i ∈ e)).card = 2 := by revert i; decide
  have select : ∀ e ∈ tetra, (e∩picked).Nonempty := by decide
  have old : F ⊆ lost H X := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨j, hj⟩ := select a ha
    apply mem_sdiff.mpr
    refine ⟨present a ha,fun h => disjoint_left.mp (mem_filter.mp h).2
      (mem_map.mpr ⟨j,(mem_inter.mp hj).1,rfl⟩) (mem_map.mpr ⟨j,(mem_inter.mp hj).2,rfl⟩)⟩
  have rank (e : Finset V) (he : e ∈ F) : e.card = 3 := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    simpa using base a ha
  have on (i : Fin 6) : f i ∈ H.vertices := by
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (tetra.filter fun e => i ∈ e).card by rw [each]; decide)
    exact H.contained _ (present e (mem_filter.mp he).1)
      (mem_map.mpr ⟨i,(mem_filter.mp he).2,rfl⟩)
  have all3 (i : Fin 6) : triples H (f i) ⊆ F := by
    let Z := (tetra.filter fun e => i ∈ e).image (fun e => e.map f)
    have sub : Z ⊆ triples H (f i) := by
      intro e he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      have hits := (mem_filter.mp ha).2
      have mem := (mem_filter.mp ha).1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨present a mem,mem_map.mpr ⟨i,hits,rfl⟩⟩,
        by simpa using base a mem⟩
    have zc : Z.card = 2 := (map_family f _).trans (each i)
    have eq := eq_of_subset_of_card_le sub (by rw [zc]; exact triples_le_two fail.admissible sz mixed _ (on i))
    rw [← eq]
    exact image_subset_image (filter_subset _ _)
  have qt (i : Fin 6) : (quads H (f i)).card ≤ 1 := by
    have sub : (tetra.filter fun e => i ∈ e).image (fun e => e.map f) ⊆ triples H (f i) := by
      intro e he
      obtain ⟨b,hb,rfl⟩ := mem_image.mp he
      obtain ⟨hbt,ib⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨present b hbt,mem_map.mpr ⟨i,ib,rfl⟩⟩,
        by simpa using base b hbt⟩
    have low := card_le_card sub
    rw [map_family,each] at low
    have cap := fail.admissible.degree _ (on i)
    have total := degree_counts sz (f i)
    omega
  have four (y : V) (hy : y ∈ Y) (e : Finset V) (he : e ∈ (H.delete X).pencil y) :
      e.card = 4 := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp hy
    obtain ⟨surv,hit⟩ := mem_filter.mp he
    have eh := (mem_filter.mp surv).1
    rcases sz e eh with t|q
    · have ef := old (all3 i (mem_filter.mpr ⟨mem_filter.mpr ⟨eh,hit⟩,t⟩))
      exact ((mem_sdiff.mp ef).2 surv).elim
    · exact q
  have loss (e : Finset V) (he : e ∈ (H.delete X).edges) : (e∩Y).card ≤ 2 := by
    let A : Finset (Fin 6) := {0,1,2}
    let B : Finset (Fin 6) := {0,3,4}
    have both : Y ⊆ A.map f ∪ B.map f := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
      have h : ∀ i ∈ forbiddenFour, i ∈ A ∨ i ∈ B := by decide
      rcases h i hi with a|b
      · exact mem_union_left _ (mem_map.mpr ⟨i,a,rfl⟩)
      · exact mem_union_right _ (mem_map.mpr ⟨i,b,rfl⟩)
    have cap (S : Finset (Fin 6)) (hs : S ∈ tetra) : (e∩S.map f).card ≤ 1 := by
      apply lin e (mem_filter.mp he).1 _ (present S hs)
      rintro rfl
      exact (mem_sdiff.mp (old (mem_image.mpr ⟨S,hs,rfl⟩))).2 he
    have c1 := cap A (by decide)
    have c2 := cap B (by decide)
    have sub : e∩Y ⊆ (e∩A.map f) ∪ (e∩B.map f) := by
      intro v hv
      obtain ⟨ve,vy⟩ := mem_inter.mp hv
      rcases mem_union.mp (both vy) with va|vb
      · exact mem_union_left _ (mem_inter.mpr ⟨ve,va⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨ve,vb⟩)
    have low := (card_le_card sub).trans (card_union_le _ _)
    omega
  have vertices : X∪Y = (univ : Finset (Fin 6)).map f := by
    change picked.map f ∪ forbiddenFour.map f = _
    rw [← map_union,show picked ∪ forbiddenFour = univ by decide]
  have n := congrArg card vertices
  simp only [card_map,card_univ,Fintype.card_fin] at n
  have xsize : X.card = 2 := (card_map ..).trans (by decide)
  have wF : edgeSum F = 24 := by
    unfold edgeSum
    rw [sum_const_nat (show ∀ e ∈ F, edgeWeight e.card = 6 by intro e he; simp [edgeWeight,rank e he]),nF]
  have lower : 24 ≤ edgeSum (lost H X) := by
    rw [← wF]
    exact sum_le_sum_of_subset_of_nonneg old (by simp)
  have cost : (∑ y ∈ Y, 4*(quads H y).card) =
      4*(quads H (f 1)).card + 4*(quads H (f 2)).card +
      4*(quads H (f 3)).card + 4*(quads H (f 4)).card := by
    change ∑ y ∈ forbiddenFour.map f, _ = _
    rw [sum_map]
    simp [forbiddenFour,add_assoc]
  apply forbid_double_quad fail lin sz X Y (by
    rw [vertices]
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    exact on i) (card_pos.mp (by omega)) loss four
  rw [cost,n,xsize]
  have b1 := qt 1
  have b2 := qt 2
  have b3 := qt 3
  have b4 := qt 4
  rcases extra with ⟨g,hg⟩|⟨free₁,free₂⟩
  · obtain ⟨gp,gq⟩ := mem_filter.mp hg
    have separate : g ∉ F := fun h => by have := rank g h; omega
    have more : insert g F ⊆ lost H X := by
      apply insert_subset_iff.mpr ⟨?_,old⟩
      exact mem_sdiff.mpr ⟨(mem_filter.mp gp).1,fun h =>
        disjoint_left.mp (mem_filter.mp h).2 (mem_filter.mp gp).2
          (mem_map.mpr ⟨0,by decide,rfl⟩)⟩
    have moreWeight : 28 ≤ edgeSum (lost H X) := by
      have le := sum_le_sum_of_subset_of_nonneg (f := fun e : Finset V => edgeWeight e.card)
        more (by simp)
      rw [sum_insert separate,show edgeWeight g.card = 4 by simp [edgeWeight,gq],
        show (∑ e ∈ F, edgeWeight e.card) = 24 from wF] at le
      exact le
    omega
  · omega

end SparseTuran.HY.Terminal
