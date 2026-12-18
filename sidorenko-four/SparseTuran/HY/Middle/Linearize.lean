import SparseTuran.HY.Prelinear.Switch

namespace SparseTuran.HY

open Finset Terminal Prelinear

variable {V : Type*} [DecidableEq V] {H : Hypergraph V}

/-- Claim 13. Two overlapping quadruples would either have a shared third
edge or allow one of the two labelled switches. -/
theorem MinimalFailure.linear_of_no_overlaps (fail : MinimalFailure H) (sz : LegalSizes H)
    (noBad : NoBad H)
    (same : ∀ e ∈ H.edges, ∀ f ∈ H.edges, e ≠ f → e.card = f.card → (e∩f).card+2 ≤ e.card)
    (mixed : MixedThin H) : Linear H := by
  have gap : PairGap H := by
    intro e he f hf ne
    rcases sz e he with e3|e4 <;> rcases sz f hf with f3|f4
    · exact same e he f hf ne (e3.trans f3.symm)
    · have := mixed e he f hf e3 f4
      omega
    · have t := mixed f hf e he f3 e4
      rw [inter_comm] at t
      omega
    · exact same e he f hf ne (e4.trans f4.symm)
  intro a ha b hb ab
  by_contra! many
  have bound := gap a ha b hb ab
  have sbound := gap b hb a ha ab.symm
  rw [inter_comm] at sbound
  have wa := sz a ha
  have wb := sz b hb
  have sa : a.card = 4 := by omega
  have sb : b.card = 4 := by omega
  have is : (a∩b).card = 2 := by omega
  obtain ⟨u,v,uv,eq⟩ := card_eq_two.mp is
  have uab : u ∈ a ∩ b := by simp [eq]
  have vab : v ∈ a ∩ b := by simp [eq]
  obtain ⟨ua,ub⟩ := mem_inter.mp uab
  obtain ⟨va,vb⟩ := mem_inter.mp vab
  have cu := overlap_cubic fail noBad ha hb ab sa sb uv ua ub va vb
  have cv := overlap_cubic fail noBad ha hb ab sa sb uv.symm va vb ua ub
  obtain ⟨f,hf,uf,fa,fb,pu⟩ := third_at cu ab (mem_filter.mpr ⟨ha,ua⟩) (mem_filter.mpr ⟨hb,ub⟩)
  obtain ⟨g,hg,vg,ga,gb,pv⟩ := third_at cv ab (mem_filter.mpr ⟨ha,va⟩) (mem_filter.mpr ⟨hb,vb⟩)
  by_cases eq : f = g
  · exact third_shared fail noBad uv ha ab sa sb ua ub va uf fa fb pu (eq.symm ▸ pv)
  · let c : Cross H := ⟨u,v,a,b,f,g,uv,ha,hb,hf,hg,sa,sb,ab,fa,fb,ga,gb,eq,ua,ub,va,vb,uf,vg,pu,pv⟩
    rcases le_total c.g.card c.f.card with order|order
    · exact c.contradiction fail sz noBad mixed gap order
    · exact c.swap.contradiction fail sz noBad mixed gap order

/-- Convenient input form of Claim 13, deriving the equal-size gap bound
from the already proved Claims 9 and 10. -/
theorem MinimalFailure.linear_of_boundary (fail : MinimalFailure H) (sz : LegalSizes H)
    (fb : FourBoundary H) (noBad : NoBad H) (mixed : MixedThin H) : Linear H := by
  apply fail.linear_of_no_overlaps sz noBad _ mixed
  intro e he f hf ne size
  have smaller : (e∩f).card < e.card := by
    by_contra! le
    have eq := eq_of_subset_of_card_le (inter_subset_left (s₁:=e) (s₂:=f)) le
    have sub : e ⊆ f := eq ▸ inter_subset_right
    exact ne (fail.no_contained_edges he hf sub)
  have admissSize := sz e he
  have ne1 := fail.no_near_equal fb he hf ne size (by omega)
  omega

end SparseTuran.HY
