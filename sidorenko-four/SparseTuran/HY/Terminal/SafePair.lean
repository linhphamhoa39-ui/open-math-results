import SparseTuran.HY.Terminal.Boundary
import SparseTuran.HY.Terminal.CubicTriple

namespace SparseTuran.HY.Terminal

open Finset

variable {V : Type*} [DecidableEq V] {H : Hypergraph V}

/-- Every point of a triple other than a degree-two point is cubic (Claim 18). -/
def CubicPartners (H : Hypergraph V) :=
  ∀ e ∈ H.edges, e.card = 3 → ∀ z ∈ e, H.degree z = 2 → ∀ v ∈ e, v ≠ z → H.degree v = 3

theorem shortened_triple (sz : LegalSizes H) {u : V} {Y f : Finset V}
    (single : SingleLoss H {u} Y) (hf : f ∈ (H.delete {u}).edges)
    (two : (f \ Y).card = 2) : f.card = 3 ∧ (f ∩ Y).Nonempty := by
  have r := sz f (mem_filter.mp hf).1
  have loss := single f hf
  have count := card_sdiff_add_card_inter f Y
  exact ⟨by omega,card_pos.mp (by omega)⟩

/-- If each newly shortened triple loses a quadratic point, its two remaining
cubic points have at least two distinct outside edges after reduction. -/
theorem protected_pairs (fail : MinimalFailure H) (lin : Linear H) (sz : LegalSizes H)
    (partners : CubicPartners H) {u : V} {Y base : Finset V}
    (hb : base ∈ H.edges) (ub : u ∈ base) (inside : Y ⊆ base)
    (allLow : ∀ z ∈ Y, ∀ f ∈ (H.delete {u}).pencil z, f.card = 3 → H.degree z = 2) :
    let s := single_on_edge (X := {u}) lin hb (by simpa using ub) inside
    let r := single_room sz s
    2*b0 (reduced H {u} Y r) + b1 (reduced H {u} Y r) ≤ 0 := by
  intro s r
  apply le_of_eq
  apply no_correction (linear_reduce lin {u} Y r.can)
  intro d hd two
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hd
  obtain ⟨three,z,hz⟩ := shortened_triple sz s hf two
  obtain ⟨zf,zy⟩ := mem_inter.mp hz
  obtain ⟨x,y,diff,eq⟩ := card_eq_two.mp two
  have xe : x ∈ f \ Y := by simp [eq]
  have ye : y ∈ f \ Y := by simp [eq]
  have fh := (mem_filter.mp hf).1
  have deg (v : V) (hv : v ∈ f \ Y) := partners f fh three z zf
    (allLow z zy f (mem_filter.mpr ⟨hf,zf⟩) three) v (mem_sdiff.mp hv).1
    (fun eq => (mem_sdiff.mp hv).2 (eq.symm ▸ zy))
  have orig := outsidePair_card lin fh diff (mem_sdiff.mp xe).1 (mem_sdiff.mp ye).1
  rw [deg x xe,deg y ye] at orig
  have bounds := pair_boundary lin r hf xe ye
    (base_misses_pair lin hb hf (inside zy) zf zy xe ye)
    (mem_filter.mpr ⟨hb,ub⟩ : base ∈ H.pencil u)
    (fun f hf hu => mem_filter.mpr ⟨(mem_outsidePair.mp hf).1,hu⟩)
  change (outsidePair H f x y).card + 1 ≤ (H.pencil u).card + (boundary (reduced H {u} Y r) {f \ Y}).card at bounds
  change 2 ≤ (boundary (reduced H {u} Y r) {f \ Y}).card
  have cap := fail.admissible.degree u (H.contained base hb ub)
  change (H.pencil u).card ≤ 3 at cap
  omega

theorem one_surviving (H : Hypergraph V) {u z : V} {base : Finset V}
    (hb : base ∈ H.edges) (ub : u ∈ base) (zb : z ∈ base) (two : H.degree z = 2) :
    ((H.delete {u}).pencil z).card ≤ 1 := by
  have sub : (H.delete {u}).pencil z ⊆ (H.pencil z).erase base := by
    intro f hf
    obtain ⟨hf,hz⟩ := mem_filter.mp hf
    obtain ⟨hh,hd⟩ := mem_filter.mp hf
    exact mem_erase.mpr ⟨fun e => (disjoint_singleton_right.mp hd) (e.symm ▸ ub),mem_filter.mpr ⟨hh,hz⟩⟩
  have before := card_erase_add_one (mem_filter.mpr ⟨hb,zb⟩ : base ∈ H.pencil z)
  change ((H.pencil z).erase base).card + 1 = (H.pencil z).card at before
  have count := card_le_card sub
  change (H.pencil z).card = 2 at two
  omega

theorem single_other_cost {u z : V} {base : Finset V} (hb : base ∈ H.edges) (ub : u ∈ base)
    (zb : z ∈ base) (two : H.degree z = 2) : atCost H {u} z ≤ 4 := by
  have count := one_surviving H hb ub zb two
  unfold atCost
  have up := sum_le_sum (s := (H.delete {u}).pencil z)
    (g := fun _ => 4) (fun f _ => (show penalty f ≤ 4 by unfold penalty; split <;> omega))
  simp only [sum_const_nat (fun _ _ => rfl)] at up
  omega

/-- Claim 19. A cubic neighbour of a degree-two vertex has precisely one
triple and two quadruples. -/
theorem claim19 (fail : MinimalFailure H) (lin : Linear H) (sz : LegalSizes H)
    (partners : CubicPartners H) {e : Finset V} (he : e ∈ H.edges) (three : e.card = 3)
    {u z : V} (uz : u ≠ z) (ue : u ∈ e) (ze : z ∈ e) (low : H.degree z = 2) :
    (triples H u).card = 1 ∧ (quads H u).card = 2 := by
  have uv := H.contained e he ue
  have cubic := partners e he three z ze low u ue uz
  have eq := degree_counts sz u
  obtain ⟨ht,hq⟩ := claim16 fail lin sz u uv cubic
  have t := card_pos.mpr ht
  have q := card_pos.mpr hq
  by_contra contrary
  have nt : (triples H u).card=2 := by omega
  have nq : (quads H u).card=1 := by omega
  have sub : ({z} : Finset V) ⊆ e := singleton_subset_iff.mpr ze
  let s := single_on_edge (X := {u}) lin he (by simpa using ue) sub
  let r := single_room sz s
  apply forbidden fail lin {u} {z} (union_subset (singleton_subset_iff.mpr uv)
    (singleton_subset_iff.mpr (H.contained e he ze))) (by simp) r
    (protected_pairs fail lin sz partners he ue sub (by intro y hy f hf hs; obtain rfl := mem_singleton.mp hy; exact low))
  have dc := total_damage sz s
  have cost := single_other_cost he ue ze low
  rw [sum_singleton] at dc
  rw [lost_single,pencil_weight sz,nt,nq]
  simp [← insert_eq,uz]
  omega

end SparseTuran.HY.Terminal
