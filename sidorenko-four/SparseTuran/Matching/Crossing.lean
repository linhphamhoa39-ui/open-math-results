import SparseTuran.Matching.Maximum

namespace SparseTuran.Matching

open Finset

variable {A V : Type*} [DecidableEq A] [DecidableEq V]

def boundary (L M : Finset A) (ends : A → Finset V) : Finset A :=
  L.filter fun a => (ends a ∩ covered ends M).card = 1

def external (L M : Finset A) (ends : A → Finset V) (m : A) : Finset A :=
  (boundary L M ends).filter fun a => (ends a ∩ ends m).Nonempty

def linksAt (L : Finset A) (ends : A → Finset V) (v : V) : Finset A :=
  L.filter fun a => v ∈ ends a

variable {L M : Finset A} {ends : A → Finset V}

omit [DecidableEq A] in
theorem ends_covered {m : A} (hm : m ∈ M) : ends m ⊆ covered ends M :=
  fun _ hv => mem_biUnion.mpr ⟨m,hm,hv⟩

omit [DecidableEq A] in
theorem crossing_endpoints (two : ∀ a ∈ L, (ends a).card = 2)
    {m a : A} (hm : m ∈ M) (ha : a ∈ external L M ends m) :
    ∃ x ∈ ends m, ∃ y ∉ covered ends M, ends a = {x,y} := by
  have ⟨hbd,ht⟩ := mem_filter.mp ha
  have ⟨hal,hc⟩ := mem_filter.mp hbd
  obtain ⟨x,hx⟩ := ht
  have ⟨hxa,hxm⟩ := mem_inter.mp hx
  have heq : ends a ∩ covered ends M = {x} := by
    apply (eq_of_subset_of_card_le (singleton_subset_iff.mpr
      (mem_inter.mpr ⟨hxa,ends_covered hm hxm⟩)) _).symm
    simp [hc]
  have hcard := card_sdiff_add_card_inter (ends a) (covered ends M)
  rw [two a hal,hc] at hcard
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (ends a \ covered ends M).card by omega)
  obtain ⟨hya,hyn⟩ := mem_sdiff.mp hy
  have ne : x ≠ y := fun eq => hyn (eq ▸ ends_covered hm hxm)
  refine ⟨x,hxm,y,hyn,?_⟩
  apply (eq_of_subset_of_card_le (insert_subset_iff.mpr
    ⟨hxa,singleton_subset_iff.mpr hya⟩) _).symm
  simp [two a hal,ne]

omit [DecidableEq A] in
private theorem crosses_only_at (hM : Maximum L ends M) {a m : A} {x y : V}
    (hm : m ∈ M) (hx : x ∈ ends m) (hy : y ∉ covered ends M) (ea : ends a = {x,y}) :
    a ∉ M ∧ ∀ c ∈ M, c ≠ m → Disjoint (ends a) (ends c) := by
  have yina : y ∈ ends a := by simp [ea]
  constructor
  · intro ha
    exact hy (ends_covered ha yina)
  · intro c hc ne
    rw [disjoint_left]
    intro w hw hwc
    rw [ea] at hw
    rcases mem_insert.mp hw with rfl|hy'
    · exact disjoint_left.mp (hM.dis hm hc ne.symm) hx hwc
    · obtain rfl := mem_singleton.mp hy'
      exact hy (ends_covered hc hwc)

private theorem two_coordinates {I X Y : Type*} (f : I → X) (g : I → Y)
    (near : ∀ a b, f a = f b ∨ g a = g b) :
    (∀ a b, f a = f b) ∨ (∀ a b, g a = g b) := by
  classical
  by_cases h : ∀ a b, f a = f b
  · exact Or.inl h
  right
  push_neg at h
  obtain ⟨a,b,ne⟩ := h
  have eq := (near a b).resolve_left ne
  have base (v : I) : g v = g a := by
    by_cases va : f v = f a
    · exact ((near v b).resolve_left (fun h => ne (va.symm.trans h))).trans eq.symm
    · exact (near v a).resolve_left va
  exact fun u v => (base u).trans (base v).symm

/-- All links from a matched pair to unmatched vertices share one endpoint. -/
theorem external_star (hM : Maximum L ends M) (two : ∀ a ∈ L, (ends a).card = 2)
    {m : A} (hm : m ∈ M) (nonempty : (external L M ends m).Nonempty) :
    ∃ v, external L M ends m ⊆ linksAt L ends v := by
  classical
  let I := ↥(external L M ends m)
  have witnesses (i : I) := crossing_endpoints two hm i.property
  choose x hx y hy e using witnesses
  have near (a b : I) : x a = x b ∨ y a = y b := by
    by_contra! h
    have dis : Disjoint (ends a.val) (ends b.val) := by
      rw [e a,e b,disjoint_left]
      intro w hw hw'
      simp only [mem_insert,mem_singleton] at hw hw'
      rcases hw with h₁|h₁ <;> rcases hw' with h₂|h₂
      · exact h.1 (h₁.symm.trans h₂)
      · exact hy b ((h₁.symm.trans h₂) ▸ ends_covered hm (hx a))
      · exact hy a ((h₂.symm.trans h₁) ▸ ends_covered hm (hx b))
      · exact h.2 (h₁.symm.trans h₂)
    have oldA := crosses_only_at hM hm (hx a) (hy a) (e a)
    have oldB := crosses_only_at hM hm (hx b) (hy b) (e b)
    apply no_two_for_one hM hm ((mem_filter.mp (mem_filter.mp a.property).1).1)
      ((mem_filter.mp (mem_filter.mp b.property).1).1) _ dis oldA.1 oldB.1 oldA.2 oldB.2
    exact fun eq => h.1 (congrArg x (Subtype.ext eq))
  obtain ⟨a,ha⟩ := nonempty
  let i : I := ⟨a,ha⟩
  rcases two_coordinates x y near with same|same
  · refine ⟨x i,?_⟩
    intro b hb
    let j : I := ⟨b,hb⟩
    refine mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1,?_⟩
    change x i ∈ ends j.val
    rw [e j, same i j]
    simp
  · refine ⟨y i,?_⟩
    intro b hb
    let j : I := ⟨b,hb⟩
    refine mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1,?_⟩
    change y i ∈ ends j.val
    rw [e j, same i j]
    simp

theorem external_le_four (hM : Maximum L ends M) (two : ∀ a ∈ L, (ends a).card = 2)
    (degree : ∀ v, (linksAt L ends v).card ≤ 4) {m : A} (hm : m ∈ M) :
    (external L M ends m).card ≤ 4 := by
  by_cases nonempty : (external L M ends m).Nonempty
  · obtain ⟨v,hs⟩ := external_star hM two hm nonempty
    exact (card_le_card hs).trans (degree v)
  · simp [not_nonempty_iff_eq_empty.mp nonempty]

end SparseTuran.Matching
