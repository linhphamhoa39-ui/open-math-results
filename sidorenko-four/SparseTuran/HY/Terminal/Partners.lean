import SparseTuran.HY.Terminal.Exposed

namespace SparseTuran.HY.Terminal

open Finset

variable {V : Type*} [DecidableEq V] {H : Hypergraph V}

/-- One cubic point cannot account for an entire triple. The intermediate
reduced graph may contain an exposed pair, in which case both reductions are
compared directly with the original minimal failure. -/
theorem forbid_lone_cubic (fail : MinimalFailure H) (lin : Linear H) (sz : LegalSizes H)
    (only : TwoTriples H) {u : V} {e : Finset V} (he : e ∈ H.edges) (et : e.card = 3)
    (ue : u ∈ e) (uc : H.degree u = 3) (low : ∀ z ∈ e.erase u, H.degree z = 2) : False := by
  classical
  let Y := e.erase u
  have sub : Y ⊆ e := erase_subset _ _
  have eq : ({u} : Finset V) ∪ Y = e := by rw [←insert_eq]; exact insert_erase ue
  have sizeY : Y.card = 2 := by rw [show Y = e.erase u from rfl,card_erase_of_mem ue,et]
  let s := single_on_edge (X := {u}) lin he (by simpa using ue) sub
  let r := single_room sz s
  let K := reduced H {u} Y r
  have haveSub : ({u} : Finset V)∪Y ⊆ H.vertices := eq.symm ▸ H.contained e he
  have used : (({u} : Finset V)∪Y).Nonempty := eq.symm ▸ H.nonempty e he
  obtain ⟨adm,smaller,lift,weightBound⟩ := reduction_stats fail.admissible lin {u} Y haveSub used r
  change Admissible K at adm
  change size K < size H at smaller
  change H.τ ≤ K.τ + ({u} : Finset V).card at lift
  rw [card_singleton] at lift
  have total := total_damage sz s
  have Ycost := sum_le_sum (s := Y) (fun z hz => single_other_cost he ue (sub hz) (low z hz))
  rw [sum_const_nat (fun _ _ => rfl),sizeY] at Ycost
  have pos := card_pos.mpr (claim16 fail lin sz u (H.contained e he ue) uc).1
  have de := degree_counts sz u
  rw [eq,et,lost_single,pencil_weight sz] at weightBound
  change weight K + _ + _ ≤ _ at weightBound
  have gain : weight K + 24 ≤ weight H := by omega
  let linearK : Linear K := linear_reduce lin {u} Y r.can
  by_cases safe : ∀ d ∈ K.edges, d.card = 2 → 2 ≤ (boundary K {d}).card
  · have corr := no_correction linearK safe
    have wrong := fail.insufficient adm smaller lift
    unfold phi at wrong
    omega
  · push_neg at safe
    obtain ⟨d,hd,two,tiny⟩ := safe
    have posB := exposed_pair fail lin sz only he ue et sub s d hd two
    change 1 ≤ (boundary K {d}).card at posB
    have one : (boundary K {d}).card = 1 := by omega
    have few := few_new_pairs sz he ue sub low s
    change (pairs K).card ≤ Y.card at few
    obtain ⟨L,ok,small,step,saved,finalCorr⟩ := peel_one adm linearK hd two one (few.trans sizeY.le)
    have wrong := fail.insufficient ok (small.trans smaller) (show H.τ ≤ L.τ + 2 by omega)
    unfold phi at wrong
    omega

/-- Henning–Yeo Claim 18. Every triple contains at least two cubic points. -/
theorem claim18 (fail : MinimalFailure H) (lin : Linear H) (sz : LegalSizes H)
    (only : TwoTriples H) : CubicPartners H := by
  intro e he et z ze zlow v ve vz
  by_contra vn
  have lowV : H.degree v = 2 := by
    have hv := H.contained e he ve
    have a := fail.minimum_degree v hv
    have b := fail.admissible.degree v hv
    omega
  obtain ⟨u,ue,uc⟩ := claim17 fail lin sz only he et
  have uz : u ≠ z := fun eq => by rw [eq,zlow] at uc; omega
  have uv : u ≠ v := fun eq => by rw [eq,lowV] at uc; omega
  have small : ({z,v} : Finset V) ⊆ e.erase u := insert_subset_iff.mpr
    ⟨mem_erase.mpr ⟨uz.symm,ze⟩,singleton_subset_iff.mpr (mem_erase.mpr ⟨uv.symm,ve⟩)⟩
  have whole := eq_of_subset_of_card_le small (by rw [card_erase_of_mem ue,et]; simp [vz.symm])
  apply forbid_lone_cubic fail lin sz only he et ue uc
  intro w hw
  rw [← whole] at hw
  rcases mem_insert.mp hw with rfl|hw
  · exact zlow
  · obtain rfl := mem_singleton.mp hw; exact lowV

end SparseTuran.HY.Terminal
