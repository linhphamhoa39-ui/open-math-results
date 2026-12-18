import SparseTuran.HY.Terminal.Charges

namespace SparseTuran.HY.Terminal

open Finset

variable {V : Type*} [DecidableEq V]

def Mixed (H : Hypergraph V) :=
  ∀ x ∈ H.vertices, H.degree x = 3 → (triples H x).Nonempty ∧ (quads H x).Nonempty

theorem forbid_quad_shrinks {H : Hypergraph V} (fail : MinimalFailure H) (lin : Linear H)
    (sz : LegalSizes H) (X Y : Finset V) (sub : X∪Y ⊆ H.vertices) (used : (X∪Y).Nonempty)
    (s : SingleLoss H X Y) (four : ∀ y ∈ Y, ∀ e ∈ (H.delete X).pencil y, e.card = 4)
    (pay : 24*X.card + (∑ y ∈ Y, 2*(quads H y).card) ≤ 6*(X∪Y).card + edgeSum (lost H X)) :
    False := by
  let r := single_room sz s
  apply forbidden fail lin X Y sub used r
    (zero_of_long lin r (long_after_quad_losses sz s four))
  have h := total_damage sz s
  have h' := sum_le_sum (s := Y) (fun y hy => atCost_quads (four y hy))
  omega

/-- Henning–Yeo Claim 16. A cubic point must lie in both a triple and a
four-edge. Both reductions are taken in the original hypergraph. -/
theorem claim16 {H : Hypergraph V} (fail : MinimalFailure H) (lin : Linear H)
    (sz : LegalSizes H) : Mixed H := by
  intro x hx cubic
  have all := degree_counts sz x
  constructor
  · by_contra no
    have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp no)
    have q : (quads H x).card = 3 := by omega
    have four : ∀ y ∈ ({x} : Finset V), ∀ e ∈ (H.delete ∅).pencil y, e.card = 4 := by
      intro y hy e he
      obtain rfl := mem_singleton.mp hy
      rw [Hypergraph.delete_empty] at he
      rcases sz e (mem_filter.mp he).1 with t|t
      · exact (no ⟨e,mem_filter.mpr ⟨he,t⟩⟩).elim
      · exact t
    apply forbid_quad_shrinks fail lin sz ∅ {x} (by simpa using hx) (by simp)
      (single_point H ∅ x) four
    simp [q]
  · by_contra no
    have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp no)
    have t : (triples H x).card = 3 := by omega
    apply forbid_quad_shrinks fail lin sz {x} ∅ (by simpa using hx) (by simp)
      (by intro e he; simp) (by simp)
    rw [lost_single,pencil_weight sz]
    simp [zero,t]

theorem surviving_quad {H : Hypergraph V} (sz : LegalSizes H) {X : Finset V}
    {e : Finset V} {y : V} (one : (triples H y).card = 1) (he : e ∈ triples H y)
    (removed : ¬ Disjoint e X) : ∀ d ∈ (H.delete X).pencil y, d.card = 4 := by
  have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr he)
    (show (triples H y).card ≤ ({e} : Family V).card by rw [one,card_singleton])
  intro d hd
  obtain ⟨dh,yd⟩ := mem_filter.mp hd
  obtain ⟨hH,apart⟩ := mem_filter.mp dh
  rcases sz d hH with triple|quad
  · have dt : d ∈ triples H y := mem_filter.mpr ⟨mem_filter.mpr ⟨hH,yd⟩,triple⟩
    have de : d = e := mem_singleton.mp (eq.symm ▸ dt : d ∈ ({e} : Family V))
    exact (removed (de ▸ apart)).elim
  · exact quad

private theorem incompatible {H : Hypergraph V} (fail : MinimalFailure H) (lin : Linear H)
    (sz : LegalSizes H) {x y : V} {e : Finset V} (xy : x ≠ y)
    (ex : e ∈ triples H x) (ey : e ∈ triples H y)
    (xone : (triples H x).card = 1) (xquad : (quads H x).card = 2)
    (ytwo : (triples H y).card = 2) (yquad : (quads H y).card = 1) : False := by
  have xhit := (mem_filter.mp (mem_filter.mp ex).1).2
  have yhit := (mem_filter.mp (mem_filter.mp ey).1).2
  have eh := (mem_filter.mp (mem_filter.mp ex).1).1
  have xv := H.contained e eh xhit
  have yv := H.contained e eh yhit
  apply forbid_quad_shrinks fail lin sz {y} {x} (union_subset (singleton_subset_iff.mpr yv)
    (singleton_subset_iff.mpr xv)) (by simp) (single_point H {y} x) (by
      intro z hz
      obtain rfl := mem_singleton.mp hz
      exact surviving_quad sz xone ex (by simpa using yhit))
  rw [lost_single,pencil_weight sz]
  simp [ytwo,yquad,xquad,xy.symm,← insert_eq]

/-- Henning–Yeo Claim 21. Once every vertex is cubic, each lies in precisely
two triples and one four-edge. -/
theorem claim21 {H : Hypergraph V} (fail : MinimalFailure H) (lin : Linear H)
    (sz : LegalSizes H) (mixed : Mixed H) (regular : ∀ x ∈ H.vertices, H.degree x = 3) :
    ∀ x ∈ H.vertices, (triples H x).card = 2 ∧ (quads H x).card = 1 := by
  have types (v : V) (hv : v ∈ H.vertices) : ((triples H v).card = 1 ∧ (quads H v).card = 2) ∨
      ((triples H v).card = 2 ∧ (quads H v).card = 1) := by
    obtain ⟨a,b⟩ := mixed v hv (regular v hv)
    have eq := degree_counts sz v
    have deg := regular v hv
    have h₁ := card_pos.mpr a
    have h₂ := card_pos.mpr b
    omega
  intro x hx
  rcases types x hx with ⟨one,quad⟩|goal
  · obtain ⟨e,eq⟩ := card_eq_one.mp one
    have ex : e ∈ triples H x := by simp [eq]
    obtain ⟨pencil,three⟩ := mem_filter.mp ex
    obtain ⟨eh,xe⟩ := mem_filter.mp pencil
    have two : (e.erase x).card = 2 := by rw [card_erase_of_mem xe,three]
    obtain ⟨y,z,yz,rest⟩ := card_eq_two.mp two
    have ye : y ∈ e.erase x := by simp [rest]
    have ze : z ∈ e.erase x := by simp [rest]
    have on (v : V) (hv : v ∈ e.erase x) :
        (triples H v).card = 1 ∧ (quads H v).card = 2 := by
      have hit := (mem_erase.mp hv).2
      rcases types v (H.contained e eh hit) with h|⟨t,q⟩
      · exact h
      · exact False.elim (incompatible fail lin sz (mem_erase.mp hv).1.symm ex
          (mem_filter.mpr ⟨mem_filter.mpr ⟨eh,hit⟩,three⟩) one quad t q)
    apply False.elim
    let Y := e.erase x
    have used : ({x} : Finset V) ∪ Y = e := by rw [← insert_eq,show Y = e.erase x from rfl,insert_erase xe]
    have single := single_on_edge (X := ({x} : Finset V)) (Y := Y) lin eh
      (by simpa using xe) (erase_subset _ _)
    apply forbid_quad_shrinks fail lin sz {x} Y (used.symm ▸ H.contained e eh)
      (used.symm ▸ H.nonempty e eh) single (by
        intro v hv
        exact surviving_quad sz (on v hv).1
          (mem_filter.mpr ⟨mem_filter.mpr ⟨eh,(mem_erase.mp hv).2⟩,three⟩) (by simpa using xe))
    rw [used,three,lost_single,pencil_weight sz,
      sum_const_nat (show ∀ v ∈ Y, 2*(quads H v).card = 4 by intro v hv; rw [(on v hv).2]),
      show Y.card = 2 from two,one,quad,card_singleton]
  · exact goal

end SparseTuran.HY.Terminal
