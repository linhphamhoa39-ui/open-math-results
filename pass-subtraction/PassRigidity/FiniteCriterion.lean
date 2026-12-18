import PassRigidity.Expansion

namespace PassRigidity

/-- Displacements that separate all entries of a one-dimensional sequence. -/
def Separates (f : ℕ → ℕ) (z : ℕ) := ∀ n, f (n+z)≠f n

def PeriodicFrom (f : ℕ → ℕ) (N P : ℕ) := ∀ n, N≤n → f (n+P)=f n

/-- For any displacement, checking the transient and one period suffices. -/
theorem separates_finite {f : ℕ → ℕ} {N P z : ℕ} (hp : 0<P) (per : PeriodicFrom f N P) :
    Separates f z ↔ ∀ n<N+P, f (n+z)≠f n := by
  refine ⟨fun h n _ => h n,fun h n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<N+P
    · exact h _ small
    · have hl : N≤n-P := by omega
      have hh := ih (n-P) (by omega)
      have h₁ := per (n-P) hl
      have h₂ := per (n-P+z) (by omega)
      rw [show n-P+P=n by omega] at h₁
      rw [show n-P+z+P=n+z by omega] at h₂
      rwa [h₁,h₂]

/-- Beyond the transient the displacement test itself is periodic. -/
theorem separates_periodic {f : ℕ → ℕ} {N P z : ℕ} (per : PeriodicFrom f N P) (hz : N≤z) :
    Separates f (z+P) ↔ Separates f z := by
  have he (n : ℕ) : f (n+(z+P))=f (n+z) := by rw [←Nat.add_assoc,per _ (by omega)]
  simp only [Separates,he]

/-- Two finite tables decide inclusion of the complete displacement sets. -/
theorem separation_inclusion {g h : ℕ → ℕ} {N P : ℕ} (hp : 0<P)
    (hg : PeriodicFrom g N P) (hh : PeriodicFrom h N P) :
    (∀ z, Separates h z → Separates g z) ↔
    ∀ z<N+P, (∀ n<N+P,h (n+z)≠h n) → ∀ n<N+P,g (n+z)≠g n := by
  refine ⟨fun f z _ H => (separates_finite hp hg).mp (f z ((separates_finite hp hh).mpr H)),?_⟩
  intro f z
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases small : z<N+P
    · intro H; exact (separates_finite hp hg).mpr (f _ small ((separates_finite hp hh).mp H))
    · have hz : N≤z-P := by omega
      have h' := ih (z-P) (by omega)
      have hg' := separates_periodic hg hz
      have hh' := separates_periodic hh hz
      rw [show z-P+P=z by omega] at hg' hh'
      exact fun H => hg'.mpr (h' (hh'.mp H))

private lemma zero_before_min {S : Set ℕ} {a n : ℕ} (hs : ∀ z∈S,a≤z) (hn : n<a) : available S n=0 := by
  by_contra hx
  have hm := (game_solves S).available n
  have none : ¬∃ i, Pred S n i := by
    rintro ⟨i,hi,hs'⟩; have := hs _ hs'; omega
  rcases hm.2 0 (by omega) with ⟨i,hi,_⟩|⟨h,_⟩
  · exact none ⟨i,hi⟩
  · exact none h

/-- This sufficient base-set condition classifies every expansion simultaneously. -/
theorem separates_rigidity {S T : Set ℕ} {a : ℕ} (ha : 0<a) (hm : a∈S) (hs : ∀ z∈S,a≤z)
    (hst : S⊆T) (ht : ∀ z∈T,0<z)
    (inclusion : ∀ z, Separates (available S) z → Separates (ordinary S) z) :
    (available T=available S ↔ ∀ z∈T, Separates (available S) z) ∧
    (available T=available S → ordinary T=ordinary S) := by
  have nec (he : available T=available S) (z : ℕ) (hz : z∈T) : Separates (available S) z := by
    rw [←he]; exact no_pass_collision (game_solves T) hz (ht _ hz)
  have suff (h : ∀ z∈T, Separates (available S) z) : ordinary T=ordinary S ∧ available T=available S := by
    apply solves_unique (game_solves T)
    apply transfer (game_solves S) hst
    · intro n hh; obtain ⟨i,hip⟩ := hh
      have hz := h _ hip.2 0
      have han : a≤n := by
        by_contra hna
        rw [zero_add,zero_before_min hs (show n-i<a by omega),zero_before_min hs ha] at hz
        contradiction
      exact ⟨n-a,⟨by omega,by simpa [Nat.sub_sub_self han] using hm⟩⟩
    · exact fun z hz _ n => ⟨inclusion z (h _ hz) n,h _ hz n⟩
  exact ⟨⟨nec,fun h => (suff h).2⟩,fun he => (suff (nec he)).1⟩

end PassRigidity
