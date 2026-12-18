import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card

open Finset

namespace FibRun

abbrev Word := Finset ℕ

/-- The support of ones in a padded word of length L. Every positive suffix of
a one-run ending at a+r is followed by at least r+1 zeros. Taking the full
run gives the published condition, while shorter suffixes follow from it. -/
def Good (L : ℕ) (S : Word) : Prop :=
  (∀ i ∈ S, i < L) ∧ ∀ a r : ℕ, 0 < r → (∀ j < r, a+j ∈ S) → a+r ∉ S →
    a+2*r < L ∧ ∀ j ≤ r, a+r+j ∉ S

def shift (d : ℕ) (S : Word) : Word := S.image (d + ·)

def block (q : ℕ) (S : Word) : Word := range q ∪ shift (2*q+1) S

theorem mem_shift {a d : ℕ} {S : Word} :
    a ∈ shift d S ↔ d ≤ a ∧ a - d ∈ S := by
  simp only [shift, mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨by omega, by simpa using hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a-d, hb, by omega⟩

theorem mem_block {a q : ℕ} {S : Word} :
    a ∈ block q S ↔ a < q ∨ (2*q+1 ≤ a ∧ a-(2*q+1) ∈ S) := by
  simp [block, mem_shift]

theorem good_empty (L : ℕ) : Good L ∅ := by
  refine ⟨by simp, ?_⟩
  intro a r hr h
  simpa using h 0 hr

theorem good_extend {L M : ℕ} {S : Word} (h : Good L S) (hm : L ≤ M) : Good M S := by
  exact ⟨fun i hi => (h.1 i hi).trans_le hm, fun a r hr hj he =>
    ⟨(h.2 a r hr hj he).1.trans_le hm, (h.2 a r hr hj he).2⟩⟩

theorem good_block {L : ℕ} {S : Word} (q : ℕ) (h : Good L S) :
    Good (2*q+1+L) (block q S) := by
  constructor
  · intro i hi
    rcases mem_block.mp hi with hi | ⟨hi, hs⟩
    · omega
    · have := h.1 _ hs
      omega
  · intro a r hr hj he
    have h0 : a ∈ block q S := by simpa using hj 0 hr
    rcases mem_block.mp h0 with ha | ⟨ha, _⟩
    · have hae : a+r = q := by
        by_contra hh
        by_cases ht : a+r < q
        · exact he (mem_block.mpr (Or.inl ht))
        · have hbad := mem_block.mp (hj (q-a) (by omega))
          omega
      refine ⟨by omega, ?_⟩
      intro j hj hh
      have := mem_block.mp hh
      omega
    · set b := a-(2*q+1) with hb
      have hb' : a = (2*q+1)+b := by omega
      have hspan (j) (hj' : j<r) : b+j ∈ S := by
        rcases mem_block.mp (hj j hj') with hlow | ⟨_,hh⟩
        · omega
        · rwa [show a+j-(2*q+1)=b+j by omega] at hh
      have hend : b+r ∉ S := by
        intro hh
        apply he
        exact mem_block.mpr (Or.inr ⟨by omega, by rwa [show a+r-(2*q+1)=b+r by omega]⟩)
      obtain ⟨hlen,hzero⟩ := h.2 b r hr hspan hend
      refine ⟨by omega, ?_⟩
      intro j hj' hh
      rcases mem_block.mp hh with hx | ⟨_, hx⟩
      · omega
      · exact hzero j hj' (by rwa [show a+r+j-(2*q+1)=b+r+j by omega] at hx)

theorem good_erase {L : ℕ} {S : Word} {z : ℕ} (h : Good L S) (hz : z ∈ S)
    (hEnd : (∀ i, i+1=z → i ∉ S) ∨ z+1 ∉ S) : Good L (S.erase z) := by
  refine ⟨fun i hi => h.1 i (mem_of_mem_erase hi), ?_⟩
  intro a r hr hj he
  have hs (j) (hj' : j<r) := mem_of_mem_erase (hj j hj')
  by_cases hz' : a+r=z
  · rcases hEnd with hleft | hright
    · exact False.elim (hleft (a+(r-1)) (by omega) (hs (r-1) (by omega)))
    · have hs' (j) (hj' : j<r+1) : a+j ∈ S := by
        by_cases hjr : j<r
        · exact hs j hjr
        · rwa [show a+j=z by omega]
      obtain ⟨hL,hzero⟩ := h.2 a (r+1) (by omega) hs' (by rwa [show a+(r+1)=z+1 by omega])
      refine ⟨by omega, ?_⟩
      intro j hj' hh
      by_cases hj0 : j=0
      · exact (mem_erase.mp hh).1 (by omega)
      · exact hzero (j-1) (by omega) (by
          rw [show a+(r+1)+(j-1)=a+r+j by omega]
          exact mem_of_mem_erase hh)
  · have hend : a+r ∉ S := fun hh => he (mem_erase.mpr ⟨hz', hh⟩)
    obtain ⟨hL,hzero⟩ := h.2 a r hr hs hend
    exact ⟨hL, fun j hle hj' => hzero j hle (mem_of_mem_erase hj')⟩

end FibRun
