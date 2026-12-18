import SparseTuran.HY.PencilBudget

namespace SparseTuran.HY
open Finset Terminal
variable {V : Type*} [DecidableEq V]

/-- The score combining the even-potential and incidence bounds at a vertex
on a two-edge. The three edge sizes contribute 19, 10 and 5 respectively. -/
def starScore (k : ℕ) : ℕ := if k=2 then 19 else if k=3 then 10 else 5

theorem MinimalFailure.pair_score {H : Hypergraph V} (m : MinimalFailure H) {e : Finset V}
    (he : e ∈ H.edges) (sz : e.card=2) {x : V} (xe : x∈e) :
    ∑ d ∈ H.pencil x, starScore d.card ≤ 33 := by
  obtain ⟨s,t,_,pair⟩ := card_eq_two.mp sz
  have star : ∃ y : V, {x,y}∈H.edges := by
    rw [pair] at xe he
    rcases mem_insert.mp xe with rfl|z
    · exact ⟨t,he⟩
    · exact ⟨s,by simpa [mem_singleton.mp z,pair_comm t s] using he⟩
  obtain ⟨y,xy⟩ := star
  have charge := m.pair_star_charge xy
  have cost := m.pencil_bill (H.contained _ he xe)
  have combined : (∑ d ∈ H.pencil x, starScore d.card) + (∑ d ∈ H.pencil x, (d.erase x).card) =
      2 * edgeSum (H.pencil x) := by
    rw [← sum_add_distrib,edgeSum,mul_sum]
    apply sum_congr rfl
    intro d hd
    obtain ⟨dh,xd⟩ := mem_filter.mp hd
    have legal := m.admissible.edge_size d dh
    have rm := card_erase_add_one xd
    unfold edgeWeight starScore
    split_ifs <;> omega
  omega

/-- Henning–Yeo Claim 4. Distinct two-edges are disjoint. -/
theorem MinimalFailure.pairs_disjoint {H : Hypergraph V} (m : MinimalFailure H) {e f : Finset V}
    (he : e∈H.edges) (hf : f∈H.edges) (ez : e.card=2) (fz : f.card=2) (ne : e≠f) :
    Disjoint e f := by
  by_contra touch
  obtain ⟨x,xe,xf⟩ := not_disjoint_iff.mp touch
  have cap := m.pair_score he ez xe
  have sub : {e,f} ⊆ H.pencil x := insert_subset (mem_filter.mpr ⟨he,xe⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨hf,xf⟩))
  have lo := sum_le_sum_of_subset (f:=fun d : Finset V => starScore d.card) sub
  simp [ne,ez,fz,starScore] at lo
  unfold starScore at cap
  omega

/-- Henning–Yeo Claim 5. The other two incident edges of a cubic endpoint of
a two-edge both have size four. -/
theorem MinimalFailure.pair_cubic {H : Hypergraph V} (m : MinimalFailure H) {e f : Finset V}
    (he : e∈H.edges) (hf : f∈H.edges) (sz : e.card=2) (ne : e≠f) {x : V}
    (xe : x∈e) (xf : x∈f) (deg : H.degree x=3) : f.card=4 := by
  have cap := m.pair_score he sz xe
  have sub : {e,f} ⊆ H.pencil x := insert_subset (mem_filter.mpr ⟨he,xe⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨hf,xf⟩))
  have no : ¬ H.pencil x ⊆ {e,f} := by
    intro all
    have le := card_le_card all
    change (H.pencil x).card=3 at deg
    simp [ne] at le; omega
  obtain ⟨g,gp,gout⟩ := not_subset.mp no
  have gs : g ≠ e ∧ g ≠ f := by simpa using gout
  have ext := insert_subset gp sub
  have lo := sum_le_sum_of_subset (f:=fun d : Finset V => starScore d.card) ext
  have size := m.admissible.edge_size _ hf
  have nf : f.card ≠ 2 := fun z => disjoint_left.mp (m.pairs_disjoint he hf sz z ne) xe xf
  have lb : 5 ≤ starScore g.card := by unfold starScore; split_ifs <;> decide
  by_contra bad
  have three : f.card=3 := by omega
  simp only [sum_insert (show g ∉ ({e,f} : Family V) by simpa using gs),sum_insert (show e ∉ ({f} : Family V) by simpa),sum_singleton,sz,three] at lo
  change starScore g.card + (19+10) ≤ _ at lo
  omega

end SparseTuran.HY
