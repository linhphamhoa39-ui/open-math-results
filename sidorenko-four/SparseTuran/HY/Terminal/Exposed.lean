import SparseTuran.HY.Terminal.SafePair
import SparseTuran.HY.Terminal.Peel

namespace SparseTuran.HY.Terminal

open Finset

variable {V : Type*} [DecidableEq V] {H : Hypergraph V}

theorem few_new_pairs (sz : LegalSizes H) {u : V} {Y base : Finset V}
    (hb : base ∈ H.edges) (ub : u ∈ base) (inside : Y ⊆ base)
    (low : ∀ z ∈ Y, H.degree z = 2) (s : SingleLoss H {u} Y) :
    (pairs (reduced H {u} Y (single_room sz s))).card ≤ Y.card := by
  classical
  let arms := Y.biUnion ((H.delete {u}).pencil ·)
  have sub : pairs (reduced H {u} Y (single_room sz s)) ⊆ arms.image (· \ Y) := by
    intro d hd
    obtain ⟨hd,ds⟩ := mem_filter.mp hd
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hd
    obtain ⟨_,z,hz⟩ := shortened_triple sz s hf ds
    obtain ⟨zf,zy⟩ := mem_inter.mp hz
    exact mem_image.mpr ⟨f,mem_biUnion.mpr ⟨z,zy,mem_filter.mpr ⟨hf,zf⟩⟩,rfl⟩
  apply (card_le_card sub).trans (card_image_le.trans ?_)
  have bound := card_biUnion_le (s := Y) (t := (H.delete {u}).pencil)
  have count := sum_le_sum (s := Y) (fun y hy => one_surviving H hb ub (inside hy) (low y hy))
  simp only [sum_const_nat (fun _ _ => rfl),Nat.mul_one] at count
  exact bound.trans count

/-- Even without Claim 18, every new pair has an outside edge. If both its
points have degree two, only triples can occur as touching deleted edges. -/
theorem exposed_pair (fail : MinimalFailure H) (lin : Linear H) (sz : LegalSizes H)
    (only : TwoTriples H) {u : V} {Y base : Finset V}
    (hb : base ∈ H.edges) (ub : u ∈ base) (triple : base.card = 3) (inside : Y ⊆ base)
    (s : SingleLoss H {u} Y) (d : Finset V) (hd : d ∈ (reduced H {u} Y (single_room sz s)).edges)
    (two : d.card = 2) : 1 ≤ (boundary (reduced H {u} Y (single_room sz s)) {d}).card := by
  classical
  let r := single_room sz s
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hd
  obtain ⟨_,z,hz⟩ := shortened_triple sz s hf two
  obtain ⟨zf,zy⟩ := mem_inter.mp hz
  obtain ⟨x,y,diff,eq⟩ := card_eq_two.mp two
  have xe : x ∈ f \ Y := by simp [eq]
  have ye : y ∈ f \ Y := by simp [eq]
  have fh := (mem_filter.mp hf).1
  have xv := H.contained f fh (mem_sdiff.mp xe).1
  have yv := H.contained f fh (mem_sdiff.mp ye).1
  have dl := fail.minimum_degree x xv
  have dr := fail.minimum_degree y yv
  have orig := outsidePair_card lin fh diff (mem_sdiff.mp xe).1 (mem_sdiff.mp ye).1
  let miss := base_misses_pair lin hb hf (inside zy) zf zy xe ye
  have bp : base ∈ H.pencil u := mem_filter.mpr ⟨hb,ub⟩
  have uv := H.contained base hb ub
  change 1 ≤ (boundary (reduced H {u} Y r) {f \ Y}).card
  by_cases both : H.degree x = 2 ∧ H.degree y = 2
  · have loss (g : Finset V) (hg : g ∈ outsidePair H f x y) (ug : u ∈ g) : g ∈ triples H u := by
      obtain ⟨gh,_,other⟩ := mem_outsidePair.mp hg
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨gh,ug⟩,?_⟩
      rcases other with xg|yg
      · exact only x xv both.1 g (mem_filter.mpr ⟨gh,xg⟩)
      · exact only y yv both.2 g (mem_filter.mpr ⟨gh,yg⟩)
    have cut := pair_boundary lin r hf xe ye miss (mem_filter.mpr ⟨bp,triple⟩ : base ∈ triples H u) loss
    change (outsidePair H f x y).card + 1 ≤ (triples H u).card + _ at cut
    have cap := tris_at_most fail sz (claim16 fail lin sz) u uv
    omega
  · have cut := pair_boundary lin r hf xe ye miss bp
      (fun g hg ug => mem_filter.mpr ⟨(mem_outsidePair.mp hg).1,ug⟩)
    change (outsidePair H f x y).card + 1 ≤ (H.pencil u).card + _ at cut
    have cap := fail.admissible.degree u uv
    change (H.pencil u).card ≤ 3 at cap
    omega

end SparseTuran.HY.Terminal
