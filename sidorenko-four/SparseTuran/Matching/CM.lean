import SparseTuran.Matching.Cover

namespace SparseTuran.Matching

open Finset

variable {V : Type*} [DecidableEq V]

/-- Removing the edges at a point and then adjoining it to a transversal. -/
theorem restore_point (E : Family V) (P T : Finset V) (q : V) (hq : q ∈ P)
    (sub : T ⊆ P.erase q) (ht : Hits (E \ incident E q) T) :
    insert q T ⊆ P ∧ Hits E (insert q T) := by
  refine ⟨insert_subset_iff.mpr ⟨hq,sub.trans (erase_subset _ _)⟩,?_⟩
  intro e he
  by_cases h : q ∈ e
  · exact ⟨q,h,mem_insert_self _ _⟩
  obtain ⟨x,hx,hT⟩ := ht e (mem_sdiff.mpr ⟨he,fun hi => h (mem_filter.mp hi).2⟩)
  exact ⟨x,hx,mem_insert_of_mem hT⟩

/-- Chvátal–McDiarmid's uniform four-graph bound with an explicit finite
vertex set. Isolated vertices are allowed in the supplied ground set. -/
theorem cm_cover (P : Finset V) (E : Family V) (size : Uniform E 4)
    (support : ∀ e ∈ E, e ⊆ P) :
    ∃ T ⊆ P, Hits E T ∧ 6*T.card ≤ P.card + 2*E.card := by
  classical
  by_cases low : ∀ v ∈ P, (incident E v).card ≤ 2
  · exact subquadratic_cover P E size support low
  push_neg at low
  obtain ⟨q,hq,high⟩ := low
  let E' := E \ incident E q
  have keep (e : Finset V) (he : e ∈ E') : e ∈ E ∧ q ∉ e := by
    obtain ⟨h,hn⟩ := mem_sdiff.mp he
    exact ⟨h,fun hq' => hn (mem_filter.mpr ⟨h,hq'⟩)⟩
  have nextsize : Uniform E' 4 := fun e he => size e (keep e he).1
  have nextsupport : ∀ e ∈ E', e ⊆ P.erase q := by
    intro e he x hx
    refine mem_erase.mpr ⟨?_,support e (keep e he).1 hx⟩
    rintro rfl
    exact (keep e he).2 hx
  obtain ⟨T,hT,cover,budget⟩ := cm_cover (P.erase q) E' nextsize nextsupport
  obtain ⟨sub,hit⟩ := restore_point E P T q hq hT cover
  refine ⟨insert q T,sub,hit,?_⟩
  have hI : incident E q ⊆ E := filter_subset _ _
  have es : E'.card = E.card - (incident E q).card := card_sdiff hI
  have le := card_le_card hI
  have ps := card_erase_of_mem hq
  have qc := card_insert_le q T
  have pp := card_pos.mpr ⟨q,hq⟩
  omega
termination_by P.card
decreasing_by exact card_erase_lt_of_mem hq

/-- Any degree at least three gives one unit of strict slack. -/
theorem strict_of_high (P : Finset V) (E : Family V) (size : Uniform E 4)
    (support : ∀ e ∈ E, e ⊆ P) (q : V) (hq : q ∈ P) (high : 3 ≤ (incident E q).card) :
    ∃ T ⊆ P, Hits E T ∧ 6*T.card < P.card + 2*E.card := by
  let E' := E \ incident E q
  have keep (e : Finset V) (he : e ∈ E') : e ∈ E ∧ q ∉ e := by
    obtain ⟨h,hn⟩ := mem_sdiff.mp he
    exact ⟨h,fun hq' => hn (mem_filter.mpr ⟨h,hq'⟩)⟩
  obtain ⟨T,hT,ht,budget⟩ := cm_cover (P.erase q) E'
    (fun e he => size e (keep e he).1) (by
      intro e he v hv
      exact mem_erase.mpr ⟨fun eq => (keep e he).2 (eq ▸ hv),support e (keep e he).1 hv⟩)
  obtain ⟨sub,hit⟩ := restore_point E P T q hq hT ht
  refine ⟨insert q T,sub,hit,?_⟩
  have hI : incident E q ⊆ E := filter_subset _ _
  have es : E'.card = E.card - (incident E q).card := card_sdiff hI
  have le := card_le_card hI
  have ps := card_erase_of_mem hq
  have qc := card_insert_le q T
  have pp := card_pos.mpr ⟨q,hq⟩
  omega

end SparseTuran.Matching
