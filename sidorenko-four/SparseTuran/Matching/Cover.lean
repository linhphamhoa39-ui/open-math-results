import SparseTuran.Matching.Charge
import SparseTuran.Transversal

namespace SparseTuran.Matching

open Finset

variable {V : Type*} [DecidableEq V]

def incident (E : Family V) (v : V) := E.filter fun e => v ∈ e

def doublePoints (P : Finset V) (E : Family V) :=
  P.filter fun v => (incident E v).card = 2

theorem uniform_degrees (P : Finset V) (E : Family V) (size : Uniform E 4)
    (support : ∀ e ∈ E, e ⊆ P) :
    ∑ v ∈ P, (incident E v).card = 4*E.card := by
  have h (e : Finset V) (he : e ∈ E) : (P.filter fun v => v ∈ e) = e := by
    ext v
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨support e he h,h⟩⟩
  calc
    _ = ∑ e ∈ E, (P.filter fun v => v ∈ e).card := by
      simp only [incident,card_eq_sum_ones,sum_filter]
      rw [sum_comm]
    _ = E.card*4 := sum_const_nat (by intro e he; rw [h e he,size e he])
    _ = _ := Nat.mul_comm ..

theorem twice_enough (P : Finset V) (E : Family V) (size : Uniform E 4)
    (support : ∀ e ∈ E, e ⊆ P) (low : ∀ v ∈ P, (incident E v).card ≤ 2) :
    4*E.card ≤ P.card + (doublePoints P E).card := by
  rw [← uniform_degrees P E size support]
  have h (v : V) (hv : v ∈ P) : (incident E v).card ≤
      1 + if (incident E v).card = 2 then 1 else 0 := by
    have h := low v hv
    split <;> omega
  have bound := sum_le_sum h
  rw [sum_add_distrib] at bound
  have eq : (∑ v ∈ P, if (incident E v).card = 2 then 1 else 0) = (doublePoints P E).card := by
    rw [doublePoints,card_eq_sum_ones (P.filter _),sum_filter]
  simpa only [sum_const,nsmul_eq_mul,mul_one,eq] using bound

theorem dual_degree (P : Finset V) (E : Family V) (size : Uniform E 4) (e : Finset V) :
    (linksAt (doublePoints P E) (incident E) e).card ≤ 4 := by
  by_cases he : e ∈ E
  · rw [← size e he]
    apply card_le_card
    intro v hv
    exact (mem_filter.mp (mem_filter.mp hv).2).2
  · have empty : linksAt (doublePoints P E) (incident E) e = ∅ := by
      ext v
      simp only [not_mem_empty,iff_false]
      intro hv
      exact he (mem_filter.mp (mem_filter.mp hv).2).1
    simp [empty]

theorem cover_of_matching (P : Finset V) (E : Family V) (size : Uniform E 4)
    (support : ∀ e ∈ E, e ⊆ P) {M : Finset V}
    (hM : Maximum (doublePoints P E) (incident E) M) :
    ∃ T ⊆ P, Hits E T ∧ T.card + M.card ≤ E.card := by
  classical
  let seen := covered (incident E) M
  have allowed : seen ⊆ E := by
    intro e he
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp he
    exact (mem_filter.mp hv).1
  have sc : seen.card = 2*M.card := by
    rw [show seen = M.biUnion (incident E) from rfl,card_biUnion hM.dis,
      sum_const_nat (fun v hv => (mem_filter.mp (hM.sub hv)).2),Nat.mul_comm]
  let U := E \ seen
  have points (e : U) : ∃ v, v ∈ e.val := card_pos.mp (by
    rw [size e.val (mem_sdiff.mp e.property).1]
    decide)
  choose select pick using points
  let extra := U.attach.image select
  have mP : M ⊆ P := fun _ hm => (mem_filter.mp (hM.sub hm)).1
  refine ⟨M ∪ extra,union_subset mP ?_,?_,?_⟩
  · intro v hv
    obtain ⟨e,_,rfl⟩ := mem_image.mp hv
    exact support e.val (mem_sdiff.mp e.property).1 (pick e)
  · intro e he
    by_cases hs : e ∈ seen
    · obtain ⟨v,hv,hve⟩ := mem_biUnion.mp hs
      exact ⟨v,(mem_filter.mp hve).2,mem_union_left _ hv⟩
    · let a : U := ⟨e,mem_sdiff.mpr ⟨he,hs⟩⟩
      exact ⟨select a,pick a,mem_union_right _ (mem_image_of_mem _ (mem_attach U a))⟩
  · have hc := card_union_le M extra
    have hsel := card_image_le (s := U.attach) (f := select)
    have hU : U.card = E.card - seen.card := card_sdiff allowed
    have le := card_le_card allowed
    change extra.card ≤ U.attach.card at hsel
    rw [card_attach] at hsel
    omega

theorem subquadratic_cover (P : Finset V) (E : Family V) (size : Uniform E 4)
    (support : ∀ e ∈ E, e ⊆ P) (low : ∀ v ∈ P, (incident E v).card ≤ 2) :
    ∃ T ⊆ P, Hits E T ∧ 6*T.card ≤ P.card + 2*E.card := by
  obtain ⟨M,hM⟩ := exists_maximum (doublePoints P E) (incident E)
  have lb := link_bound hM (fun a ha => (mem_filter.mp ha).2) (dual_degree P E size)
  obtain ⟨T,hT,ht,card⟩ := cover_of_matching P E size support hM
  have deg := twice_enough P E size support low
  exact ⟨T,hT,ht,by omega⟩

end SparseTuran.Matching
