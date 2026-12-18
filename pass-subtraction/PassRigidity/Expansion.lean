import PassRigidity.Compatibility

namespace PassRigidity

private lemma lift_option {S T : Set ℕ} {f : ℕ → ℕ} {n v : ℕ} (hst : S⊆T)
    (hv : OptionValue S f n v) : OptionValue T f n v := by
  obtain ⟨y,hy,he⟩ := hv; exact ⟨y,⟨hy.1,hst hy.2⟩,he⟩

/-- A simultaneous extension of a subtraction game, allowing an infinite set of new moves. -/
theorem transfer {S T : Set ℕ} {g h : ℕ → ℕ} (base : Solves S g h) (hst : S⊆T)
    (term : ∀ n, (∃ i, Pred T n i) → ∃ i, Pred S n i)
    (disjoint : ∀ z∈T, 0<z → ∀ n, g (n+z)≠g n ∧ h (n+z)≠h n) : Solves T g h := by
  constructor
  · intro n; constructor
    · rintro ⟨y,hy,he⟩; have lt := hy.1
      have hn := (disjoint _ hy.2 (by omega) y).1
      rw [Nat.add_sub_of_le lt.le] at hn; exact hn he.symm
    · intro v hv; exact lift_option hst ((base.ordinary n).2 _ hv)
  · intro n; constructor
    · rintro (⟨y,hy,he⟩|⟨mv,he⟩)
      · have lt := hy.1
        have hn := (disjoint _ hy.2 (by omega) y).2
        rw [Nat.add_sub_of_le lt.le] at hn; exact hn he.symm
      · exact (base.available n).1 (Or.inr ⟨term n mv,he⟩)
    · intro v hv; rcases (base.available n).2 _ hv with he|⟨⟨y,hy⟩,he⟩
      · exact Or.inl (lift_option hst he)
      · exact Or.inr ⟨⟨y,hy.1,hst hy.2⟩,he⟩

/-- Adding any collection of admitted moves preserves both sequences. -/
theorem expansion_values {S T : Set ℕ} {a b : ℕ} (base : BoundedGaps S a b)
    (hst : S⊆T) (hall : ∀ z∈T, Admitted a b z) : ordinary T=ordinary S ∧ available T=available S := by
  have hm := transfer (bounded_formula base) hst (fun n h => by
    obtain ⟨y,hy,hs⟩ := h
    have hp := Nat.mod_le (n-y) (a+b)
    rcases hall _ hs with ⟨hl,_⟩|⟨_,hl,_⟩ <;> exact (min_move base n).mpr (by omega))
    (fun z hz _ n => admissible_avoids base.pos base.le (hall _ hz) n)
  obtain ⟨hg,hh⟩ := solves_unique (game_solves T) hm
  obtain ⟨bg,bh⟩ := bounded_values base
  exact ⟨hg.trans bg.symm,hh.trans bh.symm⟩

/-- The expansion criterion classifies all supersets at once. -/
theorem expansion_iff {S T : Set ℕ} {a b : ℕ} (base : BoundedGaps S a b)
    (hst : S⊆T) (pos : ∀ z∈T,0<z) :
    available T=available S ↔ ∀ z∈T, Admitted a b z := by
  refine ⟨fun he z hz => ?_,fun hall => (expansion_values base hst hall).2⟩
  apply (avoidance_iff base.pos base.le).mp
  rw [←(bounded_values base).2,←he]
  exact no_pass_collision (game_solves T) hz (pos _ hz)

/-- Every pass-preserving expansion of a bounded-gap game preserves its ordinary sequence. -/
theorem pass_rigid {S T : Set ℕ} {a b : ℕ} (base : BoundedGaps S a b)
    (hst : S⊆T) (pos : ∀ z∈T,0<z) (he : available T=available S) : ordinary T=ordinary S :=
  (expansion_values base hst ((expansion_iff base hst pos).mp he)).1

/-- The gap bound also characterizes all sets with the ordinary interval formula. -/
theorem ordinary_formula_iff {S : Set ℕ} {a b : ℕ} (ha : 0<a) (hs : a∈S) (ht : b∈S)
    (bounds : ∀ s∈S, a≤s ∧ s≤b) : ordinary S=G a b ↔ BoundedGaps S a b := by
  refine ⟨fun he => ⟨ha,hs,ht,bounds,?_⟩,fun h => (bounded_values h).1⟩
  intro s hmem hsb
  let n := s+a
  have hmin := (bounds s hmem).1
  have hn : n<a+b := by dsimp [n]; omega
  have hg := (game_solves S).ordinary n
  rw [he] at hg
  have hnpos : 0<G a b n := by rw [G,Nat.mod_eq_of_lt hn]; exact Nat.div_pos (by dsimp [n]; omega) ha
  obtain ⟨y,hy,hyv⟩ := hg.2 0 hnpos
  have hlt := hy.1
  unfold G at hyv; rw [Nat.mod_eq_of_lt (show y<a+b by omega)] at hyv
  have hey : y<a := by simpa only [one_mul] using (Nat.div_lt_iff_lt_mul ha).mp (show y/a<1 by omega)
  exact ⟨n-y,hy.2,by dsimp [n] at *; omega,by dsimp [n]; omega⟩

end PassRigidity
