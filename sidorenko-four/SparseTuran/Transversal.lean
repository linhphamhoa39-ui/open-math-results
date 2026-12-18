import SparseTuran.Basic
import Mathlib.Data.Fintype.Card

namespace SparseTuran

variable {V : Type*} [DecidableEq V]

abbrev Family (V : Type*) := Finset (Finset V)

def Uniform (E : Family V) (r : ℕ) : Prop := ∀ e ∈ E, e.card = r

/-- Each edge contains a selected vertex. -/
def Hits (E : Family V) (T : Finset V) : Prop := ∀ e ∈ E, ∃ x ∈ e, x ∈ T

def Independent (E : Family V) (A : Finset V) : Prop := ∀ e ∈ E, ¬ e ⊆ A

omit [DecidableEq V] in
theorem hits_mono {E F : Family V} {T U : Finset V}
    (hEF : E ⊆ F) (hTU : T ⊆ U) (h : Hits F T) : Hits E U := by
  intro e he
  obtain ⟨x,hx,ht⟩ := h e (hEF he)
  exact ⟨x,hx,hTU ht⟩

omit [DecidableEq V] in
theorem independent_mono {E : Family V} {S T : Finset V}
    (hST : S ⊆ T) (h : Independent E T) : Independent E S :=
  fun e he h' => h e he (h'.trans hST)

theorem hits_compl_iff [Fintype V] (E : Family V) (S : Finset V) :
    Hits E Sᶜ ↔ Independent E S := by
  simp only [Hits, Independent, Finset.mem_compl, Finset.not_subset]

/-- Hitting sets and independent sets, with complementary thresholds. -/
theorem hits_or_cover {v k : ℕ} {E : Family (Fin v)} (hE : Uniform E 4) (hk : k ≤ v) :
    (∃ T, T.card ≤ v - k ∧ Hits E T) ↔ ¬ Covers v k E := by
  constructor
  · rintro ⟨T,hT,ht⟩ ⟨_,hcov⟩
    have bound : k ≤ (Tᶜ).card := by
      rw [Finset.card_compl, Fintype.card_fin]; omega
    obtain ⟨S,hs,hkS⟩ := Finset.exists_subset_card_eq bound
    obtain ⟨e,he,hes⟩ := hcov S hkS
    have ind : Independent E Tᶜ := (hits_compl_iff _ _).mp (by simpa using ht)
    exact ind e he (hes.trans hs)
  · intro hn
    have hex : ∃ S : Finset (Fin v), S.card = k ∧ Independent E S := by
      by_contra! h
      apply hn
      refine ⟨hE, ?_⟩
      intro S hS
      simpa [Independent] using h S hS
    obtain ⟨S,hS,hI⟩ := hex
    refine ⟨Sᶜ, ?_, (hits_compl_iff _ _).mpr hI⟩
    simp [Finset.card_compl,hS]

/-- Exact-cardinality dual version of the missing lower bound. -/
def TransversalTarget (m : ℕ) : Prop :=
  ∀ E : Family (Fin (7*m+3)), Uniform E 4 → E.card = 7*m+2 →
    ∃ T : Finset (Fin (7*m+3)), T.card ≤ 3*m ∧ Hits E T

private theorem enlarge {v b : ℕ} (B : Family (Fin v)) (hB : Uniform B 4) (E : Family (Fin v))
    (hE : Uniform E 4) (hl : E.card ≤ b) (hu : b ≤ B.card) :
    ∃ F, E ⊆ F ∧ Uniform F 4 ∧ F.card = b := by
  have sub : E ⊆ E ∪ B := Finset.subset_union_left
  have bd : b ≤ (E∪B).card := hu.trans (Finset.card_le_card Finset.subset_union_right)
  obtain ⟨F,ef,fb,size⟩ := Finset.exists_subsuperset_card_eq sub hl bd
  refine ⟨F,ef,?_,size⟩
  intro e he
  rcases Finset.mem_union.mp (fb he) with a|a
  · exact hE e a
  · exact hB e a

theorem exact_iff_target {m : ℕ} (B : Blocks (Fin (7*m+3)) (7*m+3) (4*m+2)) :
    turan (7*m+3) (4*m+3) = 7*m+3 ↔ TransversalTarget m := by
  have hb : Covers (7*m+3) (4*m+3) B.edges := by
    refine ⟨B.uniform,?_⟩
    intro S hs
    by_contra! h
    have := B.bound S h
    omega
  have shift : 7*m+3-(4*m+3)=3*m := by omega
  constructor
  · intro he E hE hsize
    apply (show (∃ T, T.card ≤ 3*m ∧ Hits E T) ↔ ¬Covers _ (4*m+3) E by
      simpa [shift] using hits_or_cover hE (by omega : 4*m+3≤7*m+3)).mpr
    intro hc
    have low : turan (7*m+3) (4*m+3) ≤ E.card :=
      Nat.sInf_le ⟨E,hc,rfl⟩
    omega
  · intro main
    apply Nat.le_antisymm (B.upper (by omega))
    let sizes : Set ℕ := {b | ∃ E, Covers (7*m+3) (4*m+3) E ∧ E.card = b}
    have nonempty : sizes.Nonempty := ⟨_, B.edges, hb, rfl⟩
    obtain ⟨E,hE,size⟩ := Nat.sInf_mem nonempty
    change E.card = turan (7*m+3) (4*m+3) at size
    by_contra! short
    obtain ⟨F,ef,hF,fs⟩ := enlarge B.edges B.uniform E hE.1 (by omega : E.card ≤ 7*m+2)
      (by rw [B.size]; omega)
    obtain ⟨T,ht,h⟩ := main F hF fs
    exact ((hits_or_cover hE.1 (by omega : 4*m+3≤7*m+3)).mp
      ⟨T,by omega,hits_mono ef (Finset.Subset.refl _) h⟩) hE

end SparseTuran
