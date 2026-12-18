import SparseTuran.Matching.Crossing

namespace SparseTuran.Matching

open Finset

variable {A V : Type*} [DecidableEq A] [DecidableEq V]

private theorem double_count {X Y : Type*} (S : Finset X) (T : Finset Y)
    (p : X → Y → Prop) [DecidableRel p] :
    (∑ x ∈ S, (T.filter (p x)).card) =
    ∑ y ∈ T, (S.filter (fun x => p x y)).card := by
  simp only [card_eq_sum_ones,sum_filter]
  rw [sum_comm]

variable {L M : Finset A} {ends : A → Finset V}

def charge (L M : Finset A) (ends : A → Finset V) (m : A) : ℕ :=
  (∑ v ∈ ends m, (linksAt L ends v).card) + (external L M ends m).card

theorem charge_le (hM : Maximum L ends M) (two : ∀ a ∈ L, (ends a).card = 2)
    (degree : ∀ v, (linksAt L ends v).card ≤ 4) {m : A} (hm : m ∈ M) :
    charge L M ends m ≤ 12 := by
  have h₁ := sum_le_sum (s := ends m) (fun v _ => degree v)
  simp [two m (hM.sub hm)] at h₁
  have h₂ := external_le_four hM two degree hm
  unfold charge
  omega

omit [DecidableEq A] in
private theorem unique_owner (hM : Maximum L ends M) {a : A} (ha : a ∈ boundary L M ends) :
    (M.filter (fun m => (ends a ∩ ends m).Nonempty)).card = 1 := by
  have hc := (mem_filter.mp ha).2
  obtain ⟨v,hv⟩ := card_eq_one.mp hc
  have hi : v ∈ ends a ∩ covered ends M := by simp [hv]
  obtain ⟨ha',hv'⟩ := mem_inter.mp hi
  obtain ⟨m,hm,hmv⟩ := mem_biUnion.mp hv'
  apply card_eq_one.mpr
  refine ⟨m,?_⟩
  ext k
  constructor
  · intro hk
    obtain ⟨hkm,w,hw⟩ := mem_filter.mp hk
    obtain ⟨hwa,hwk⟩ := mem_inter.mp hw
    have mem : w ∈ ends a ∩ covered ends M := mem_inter.mpr ⟨hwa,ends_covered hkm hwk⟩
    rw [hv,mem_singleton] at mem
    subst w
    apply mem_singleton.mpr
    by_contra ne
    exact disjoint_left.mp (hM.dis hkm hm ne) hwk hmv
  · intro hk
    obtain rfl := mem_singleton.mp hk
    exact mem_filter.mpr ⟨hm,v,mem_inter.mpr ⟨ha',hmv⟩⟩

theorem total_charge (hM : Maximum L ends M) (two : ∀ a ∈ L, (ends a).card = 2) :
    ∑ m ∈ M, charge L M ends m = 2 * L.card := by
  have incidence :
      (∑ m ∈ M, ∑ v ∈ ends m, (linksAt L ends v).card) =
        ∑ a ∈ L, (ends a ∩ covered ends M).card := by
    rw [← sum_biUnion hM.dis]
    have h := double_count (covered ends M) L (fun v a => v ∈ ends a)
    have eq (a : A) : (covered ends M).filter (fun v => v ∈ ends a) =
        ends a ∩ covered ends M := by ext x; simp [and_comm]
    simp_rw [eq] at h
    exact h
  have outgoing : (∑ m ∈ M, (external L M ends m).card) = (boundary L M ends).card := by
    have h := double_count M (boundary L M ends) (fun m a => (ends a ∩ ends m).Nonempty)
    calc
      _ = ∑ a ∈ boundary L M ends, (M.filter fun m => (ends a ∩ ends m).Nonempty).card := h
      _ = _ := by rw [sum_const_nat (fun a ha => unique_owner hM ha)]; simp
  simp only [charge,sum_add_distrib,incidence,outgoing]
  have bcard : (boundary L M ends).card =
      ∑ a ∈ L, if (ends a ∩ covered ends M).card = 1 then 1 else 0 := by
    simp only [boundary,card_eq_sum_ones,sum_filter]
  rw [bcard,← sum_add_distrib]
  have h (a : A) (ha : a ∈ L) : (ends a ∩ covered ends M).card +
      (if (ends a ∩ covered ends M).card = 1 then 1 else 0) = 2 := by
    have cap := card_le_card (inter_subset_left (s₁ := ends a) (s₂ := covered ends M))
    have nt := card_pos.mpr (meets_covered hM ha (card_pos.mp (by rw [two a ha]; decide)))
    rw [two a ha] at cap
    split <;> omega
  rw [sum_const_nat h, Nat.mul_comm]

theorem link_bound (hM : Maximum L ends M) (two : ∀ a ∈ L, (ends a).card = 2)
    (degree : ∀ v, (linksAt L ends v).card ≤ 4) : L.card ≤ 6 * M.card := by
  have hs := sum_le_sum (s := M) (fun m hm => charge_le hM two degree hm)
  rw [total_charge hM two] at hs
  simp at hs
  omega

/-- Every inequality in the local charge is sharp at equality in the bound. -/
theorem tight_at_pair (hM : Maximum L ends M) (two : ∀ a ∈ L, (ends a).card = 2)
    (degree : ∀ v, (linksAt L ends v).card ≤ 4) (tight : L.card = 6*M.card)
    {m : A} (hm : m ∈ M) :
    (external L M ends m).card = 4 ∧ ∀ v ∈ ends m, (linksAt L ends v).card = 4 := by
  have equal : ∑ k ∈ M, charge L M ends k = ∑ _k ∈ M, 12 := by
    rw [total_charge hM two,tight]
    simp
    omega
  have full := (sum_eq_sum_iff_of_le (fun k hk => charge_le hM two degree hk)).mp equal m hm
  have inc := sum_le_sum (s := ends m) (fun v _ => degree v)
  have outside := external_le_four hM two degree hm
  have maxsum : ∑ _v ∈ ends m, 4 = 8 := by simp [two m (hM.sub hm)]
  rw [maxsum] at inc
  unfold charge at full
  refine ⟨by omega,?_⟩
  apply (sum_eq_sum_iff_of_le (fun v _ => degree v)).mp
  rw [maxsum]
  omega

end SparseTuran.Matching
