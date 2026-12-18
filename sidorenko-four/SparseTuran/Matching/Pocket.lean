import SparseTuran.Matching.Charge

namespace SparseTuran.Matching

open Finset

variable {A V : Type*} [DecidableEq A] [DecidableEq V]
variable {L M : Finset A} {ends : A → Finset V}

theorem other_corner {s : Finset V} {x : V} (two : s.card = 2) (hx : x ∈ s) :
    ∃ z, z ≠ x ∧ s = {x,z} := by
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp two
  rw [eq] at hx
  rcases mem_insert.mp hx with rfl|hb
  · exact ⟨b,ne.symm,eq⟩
  · obtain rfl := mem_singleton.mp hb
    exact ⟨a,ne,by rw [eq,pair_comm]⟩

omit [DecidableEq A] in
theorem matched_not_external (hM : Maximum L ends M) (two : ∀ a ∈ L, (ends a).card = 2)
    {m k : A} (hk : k ∈ M) : k ∉ external L M ends m := by
  intro h
  have eq := (mem_filter.mp (mem_filter.mp h).1).2
  rw [inter_eq_left.mpr (ends_covered hk),two k (hM.sub hk)] at eq
  omega

/-- At equality the two matched endpoints of $m$ both reach the same
unmatched point $w$, whose four incident links are all in this star. -/
structure Pocket (L M : Finset A) (ends : A → Finset V) (m : A) (w : V) : Prop where
  fresh : w ∉ covered ends M
  external_eq : external L M ends m = linksAt L ends w
  arms : ∀ x ∈ ends m, ∃ a ∈ L, ends a = {x,w}

theorem exists_pocket (hM : Maximum L ends M) (two : ∀ a ∈ L, (ends a).card = 2)
    (degree : ∀ v, (linksAt L ends v).card ≤ 4) (tight : L.card = 6*M.card)
    {m : A} (hm : m ∈ M) : ∃ w, Pocket L M ends m w := by
  classical
  obtain ⟨sz,_⟩ := tight_at_pair hM two degree tight hm
  obtain ⟨w,sub⟩ := external_star hM two hm (card_pos.mp (by omega))
  have eq := eq_of_subset_of_card_le sub (by rw [sz]; exact degree w)
  have fresh : w ∉ covered ends M := by
    intro h
    obtain ⟨k,hk,hw⟩ := mem_biUnion.mp h
    have hkw : k ∈ linksAt L ends w := mem_filter.mpr ⟨hM.sub hk,hw⟩
    exact matched_not_external hM two hk (eq.symm ▸ hkw)
  refine ⟨w,fresh,eq,?_⟩
  intro x hx
  obtain ⟨z,_,corners⟩ := other_corner (two m (hM.sub hm)) hx
  by_contra! no
  have toZ : external L M ends m ⊆ linksAt L ends z := by
    intro a ha
    obtain ⟨u,hu,v,_,e⟩ := crossing_endpoints two hm ha
    have hL : a ∈ L := (mem_filter.mp (mem_filter.mp ha).1).1
    have haw : a ∈ linksAt L ends w := eq ▸ ha
    have hw : w ∈ ends a := (mem_filter.mp haw).2
    rw [e] at hw
    have vw : v = w := by
      rcases mem_insert.mp hw with h|h
      · exact (fresh (h.symm ▸ ends_covered hm hu)).elim
      · exact (mem_singleton.mp h).symm
    rw [vw] at e
    have uz : u = z := by
      rw [corners] at hu
      rcases mem_insert.mp hu with h|h
      · exact (no a hL (h ▸ e)).elim
      · exact mem_singleton.mp h
    exact mem_filter.mpr ⟨hL,by simp [e,uz]⟩
  have all := eq_of_subset_of_card_le toZ (by rw [sz]; exact degree z)
  apply matched_not_external hM two hm
  rw [all]
  exact mem_filter.mpr ⟨hM.sub hm,by simp [corners]⟩

omit [DecidableEq A] in
theorem pocket_vertices_distinct (hM : Maximum L ends M) (two : ∀ a ∈ L, (ends a).card = 2)
    {m k : A} {w z : V} (hm : m ∈ M) (hk : k ∈ M) (ne : m ≠ k)
    (p : Pocket L M ends m w) (p' : Pocket L M ends k z) : w ≠ z := by
  rintro rfl
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (ends m).card by rw [two m (hM.sub hm)]; decide)
  obtain ⟨a,ha,eq⟩ := p.arms x hx
  have he : a ∈ external L M ends k := p'.external_eq ▸
    (mem_filter.mpr ⟨ha,by simp [eq]⟩)
  obtain ⟨y,hy⟩ := (mem_filter.mp he).2
  have ⟨hya,hyk⟩ := mem_inter.mp hy
  rw [eq] at hya
  rcases mem_insert.mp hya with rfl|hy'
  · exact disjoint_left.mp (hM.dis hm hk ne) hx hyk
  · obtain rfl := mem_singleton.mp hy'
    exact p.fresh (ends_covered hk hyk)

end SparseTuran.Matching
