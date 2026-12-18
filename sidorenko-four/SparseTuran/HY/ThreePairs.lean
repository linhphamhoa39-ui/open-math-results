import SparseTuran.HY.ThreePairs.Slots
import SparseTuran.HY.ThreePortSelection
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

namespace SparseTuran.HY
open Finset
namespace ThreePairs

variable {V : Type*} [DecidableEq V]

private def inside (p : Slot → V) (U : Finset V) : Finset Slot :=
  univ.filter fun s => p s ∈ U

@[simp] private lemma mem_inside {p : Slot → V} {U : Finset V} {s : Slot} :
    s ∈ inside p U ↔ p s ∈ U := by simp [inside]

private lemma count_inside (p : Slot → V) (inj : Function.Injective p) (U : Finset V) :
    (inside p U).card ≤ U.card := by
  rw [← card_image_of_injective (inside p U) inj]
  apply card_le_card
  intro z hz
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
  exact mem_inside.mp hs

private abbrev Solution (H : Hypergraph V) (p : Slot → V) : Prop :=
  ∃ A : Finset V, Fits H A ∧ ∀ i : Fin 3, ∃ j : Fin 2, p (i,j) ∈ A

private abbrev Flexible (H : Hypergraph V) : Prop :=
  ∀ p : Slot → V, Function.Injective p → (∀ s, p s ∈ H.vertices) → Solution H p

/-- Work in an old block containing at least three slots. A point in the
remaining row can be attached by the fork or join operation in question. -/
private lemma from_side {P H : Hypergraph V} (bad : Bad P) (ih : Flexible P)
    (p : Slot → V) (inj : Function.Injective p) (many : 3 ≤ (inside p P.vertices).card)
    (liftOld : ∀ A, Fits P A → Fits H A)
    (liftOne : ∀ s, p s ∉ P.vertices → ∀ A, Fits P A → Fits H (insert (p s) A)) :
    Solution H p := by
  by_cases all : inside p P.vertices = univ
  · obtain ⟨A,fit,rows⟩ := ih p inj (fun s => mem_inside.mp (all.symm ▸ mem_univ s))
    exact ⟨A,liftOld _ fit,rows⟩
  obtain ⟨a,b,d,ne,first,second⟩ := alternatives _ many all
  obtain ⟨L,root⟩ := bad.rooted
  have finish (u : Slot) (plan : Plan (inside p P.vertices) u b)
      (ok : ({p u,p b} : Finset V) ∉ L) : Solution H p := by
    obtain ⟨pu,pb,c,outside,rows⟩ := plan
    have fit := root.fits_pair _ (mem_inside.mp pu) _ (mem_inside.mp pb) ok
    refine ⟨_,liftOne c (fun h => outside (mem_inside.mpr h)) _ fit,?_⟩
    intro i
    rcases rows i with rfl|rfl|rfl
    · exact ⟨u.2,by simp⟩
    · exact ⟨b.2,by simp⟩
    · exact ⟨c.2,by simp⟩
  by_cases ab : ({p a,p b} : Finset V) ∈ L
  · exact finish d second (fun db => ne (inj (root.unique_partner ab db)))
  · exact finish a first ab

private lemma join_side {P Q H : Hypergraph V} {e f : Finset V} {x : V}
    (op : Join P Q H e f x) (bp : Bad P) (bq : Bad Q) (ih : Flexible P)
    (p : Slot → V) (inj : Function.Injective p) (hv : ∀ s, p s ∈ H.vertices)
    (many : 3 ≤ (inside p P.vertices).card) : Solution H p := by
  apply from_side bp ih p inj many
  · intro A fit
    simpa using op.fits_merge fit (fits_empty Q)
  · intro s outside A fit
    have loc : p s = x ∨ p s ∈ P.vertices ∨ p s ∈ Q.vertices := by
      simpa only [op.vertices,mem_insert,mem_union] using hv s
    rcases loc with eq|pin|qin
    · rw [eq]; exact op.fits_new fit bq
    · exact (outside pin).elim
    · simpa [union_comm A] using op.fits_merge fit (bq.fits_single qin)

private lemma flexible {H : Hypergraph V} (bad : Bad H) : Flexible H := by
  induction bad with
  | @atom H atom =>
    intro p inj hv
    obtain ⟨e,sz,ve,_⟩ := atom
    have eq : inside p H.vertices = univ := eq_univ_of_forall (fun s => mem_inside.mpr (hv s))
    have count := count_inside p inj H.vertices
    rw [eq,ve,sz] at count
    have six : (univ : Finset Slot).card = 6 := by decide
    omega
  | @fork P H e x y bp op ih =>
    intro p inj hv
    have cover : (univ : Finset Slot) ⊆ inside p P.vertices ∪ inside p {x,y} := by
      intro s _
      have loc : p s = x ∨ p s = y ∨ p s ∈ P.vertices := by
        simpa only [op.vertices,mem_insert] using hv s
      simp only [mem_union,mem_inside,mem_insert,mem_singleton]
      tauto
    have lo := (card_le_card cover).trans (card_union_le ..)
    have hi := count_inside p inj {x,y}
    have two : ({x,y} : Finset V).card ≤ 2 := by simp [op.distinct]
    have six : (univ : Finset Slot).card = 6 := by decide
    apply from_side bp ih p inj (by omega)
    · intro A h
      exact (op.fits_extend (Or.inl rfl) h).mono (subset_insert ..)
    · intro s outside A h
      have loc : p s = x ∨ p s = y ∨ p s ∈ P.vertices := by
        simpa only [op.vertices,mem_insert] using hv s
      exact op.fits_extend (by tauto) h
  | @join P Q H e f x bp bq op ip iq =>
    intro p inj hv
    have cover : (univ : Finset Slot) ⊆ (inside p P.vertices ∪ inside p Q.vertices) ∪ inside p {x} := by
      intro s _
      have loc : p s = x ∨ p s ∈ P.vertices ∨ p s ∈ Q.vertices := by
        simpa only [op.vertices,mem_insert,mem_union] using hv s
      simp only [mem_union,mem_inside,mem_singleton]
      tauto
    by_cases many : 3 ≤ (inside p P.vertices).card
    · exact join_side op bp bq ip p inj hv many
    · have lo := (card_le_card cover).trans (card_union_le ..)
      have su := card_union_le (inside p P.vertices) (inside p Q.vertices)
      have hi := count_inside p inj {x}
      simp only [card_singleton] at hi
      have six : (univ : Finset Slot).card = 6 := by decide
      exact join_side op.opposite bq bp iq p inj hv (by omega)

end ThreePairs

/-- Henning–Yeo Lemma 9(viii) for three disjoint prescribed pairs. -/
theorem Bad.threePairFlex {H : Hypergraph V} [DecidableEq V] (bad : Bad H) : ThreePairFlex H := by
  classical
  intro A B C av bv cv ac bc cc ab aq bq
  let Y : Fin 3 → Finset V := ![A,B,C]
  have sz (i : Fin 3) : (Y i).card = 2 := by fin_cases i <;> assumption
  have sub (i : Fin 3) : Y i ⊆ H.vertices := by fin_cases i <;> assumption
  have apart (i j : Fin 3) (ne : i ≠ j) : Disjoint (Y i) (Y j) := by
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | assumption | apply Disjoint.symm; assumption
  let row (i : Fin 3) : Fin 2 ≃ ↥(Y i) := (Finset.equivFinOfCardEq (sz i)).symm
  let p (s : ThreePairs.Slot) : V := (row s.1 s.2).val
  have inj : Function.Injective p := by
    rintro ⟨i,j⟩ ⟨k,l⟩ eq
    change (row i j).val = (row k l).val at eq
    have same : i = k := by
      by_contra ne
      exact disjoint_left.mp (apart i k ne) (row i j).property (eq ▸ (row k l).property)
    subst k
    have jl : j = l := (row i).injective (Subtype.ext eq)
    simp [jl]
  obtain ⟨Z,⟨T,ht,tc,zt⟩,rows⟩ := ThreePairs.flexible bad p inj (fun s => sub _ (row s.1 s.2).property)
  have met (i : Fin 3) : ¬ Disjoint (Y i) T := by
    obtain ⟨j,hj⟩ := rows i
    exact not_disjoint_iff.mpr ⟨_,(row i j).property,zt hj⟩
  exact ⟨T,ht,tc,met 0,met 1,met 2⟩

end SparseTuran.HY
