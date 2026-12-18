import CutTest.Game
import Mathlib.Tactic.IntervalCases

namespace CutTest

/-- On positive heaps through `3p`, adding a period adds the proposed saltus. -/
def AP1 (C : List ℕ) (p s : ℕ) : Prop :=
  ∀ i : Fin (3*p), grundy C (i.val+1+p) = grundy C (i.val+1)+s

/-- The image of the first period is the complete interval from zero to `s-1`. -/
def AP2 (C : List ℕ) (p s : ℕ) : Prop :=
  ∀ g, g ∈ (List.range p).map (fun i => grundy C (i+1)) ↔ g < s

/-- Every low value in the fourth block must have a witness splitting into
at least three heaps. -/
def AP3 (C : List ℕ) (p s : ℕ) : Prop :=
  ∀ i : Fin p, ∀ g : Fin s,
    g.val ∈ values (C.filter (fun c => 2 ≤ c)) (grundy C) (3*p+i.val+1)

private theorem length_le_size {n r : ℕ} {xs : List ℕ} (h : Partition n r xs) : r ≤ n := by
  obtain ⟨rfl,rfl,hp⟩ := h
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    have := hp _ List.mem_cons_self
    simp; omega

private theorem mex_ext {xs ys : List ℕ} (h : ∀ g, g ∈ xs ↔ g ∈ ys) : mex xs = mex ys := by
  have ⟨hx,hx'⟩ := mex_spec xs
  have ⟨hy,hy'⟩ := mex_spec ys
  rcases Nat.lt_trichotomy (mex xs) (mex ys) with lt | eq | gt
  · exact False.elim (hx ((h _).mpr (hy' _ lt)))
  · exact eq
  · exact False.elim (hy ((h _).mp (hx' _ gt)))

private theorem transport {C D : List ℕ} {f g : ℕ → ℕ} {n z : ℕ}
    (rules : ∀ c, 0 < c → c < n → c ∈ C → c ∈ D)
    (heaps : ∀ x < n, f x = g x) (h : z ∈ values C f n) : z ∈ values D g n := by
  obtain ⟨c,hc,hpos,xs,part,rfl⟩ := mem_values.mp h
  have hlen := length_le_size part
  apply mem_values.mpr
  refine ⟨c,rules c hpos (by omega) hc,hpos,xs,part,?_⟩
  unfold nimSum
  congr 1
  apply List.map_congr_left
  exact fun x hx => (heaps x (term_lt_size part (by omega) hx)).symm

theorem locality {C D : List ℕ} {N : ℕ}
    (rules : ∀ c, 0 < c → c < N → (c ∈ C ↔ c ∈ D)) :
    ∀ n ≤ N, grundy C n = grundy D n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rw [grundy_eq C, grundy_eq D]
    apply mex_ext
    intro z
    exact ⟨transport (fun c hp hc => (rules c hp (hc.trans_le hn)).mp)
             (fun x hx => ih _ hx (hx.le.trans hn)),
           transport (fun c hp hc => (rules c hp (hc.trans_le hn)).mpr)
             (fun x hx => (ih _ hx (hx.le.trans hn)).symm)⟩

private def short (C : List ℕ) := [1,2,3].filter (fun c => c ∈ C)

private theorem same_rule (C : List ℕ) (c : ℕ) (hc : 0<c) (hd : c<4) :
    c ∈ C ↔ c ∈ short C := by
  have h : c ∈ [1,2,3] := by interval_cases c <;> simp
  simp [short, h]

/-- Structural recursion with fuel makes the finite instances reducible in the kernel. -/
private def bounded (C : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, n => mex (values C (bounded C fuel) n)

private theorem bounded_correct (C : List ℕ) {n fuel : ℕ} (hn : n < fuel) :
    bounded C fuel n = grundy C n := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    rw [bounded, grundy_eq]
    apply mex_ext
    intro g
    exact ⟨transport (fun _ _ _ h => h) (fun x hx => ih (n:=x) (by omega)),
           transport (fun _ _ _ h => h) (fun x hx => (ih (n:=x) (by omega)).symm)⟩

private theorem compute (C : List ℕ) (n : ℕ) : grundy C n = bounded C (n+1) n :=
  (bounded_correct C (Nat.lt_succ_self n)).symm

private theorem computeFun (C : List ℕ) : grundy C = fun n => bounded C (n+1) n :=
  funext (compute C)

/-- At period and saltus one, the first two tests need just cuts 1 and 2. -/
theorem first_two (C : List ℕ) : AP1 C 1 1 ∧ AP2 C 1 1 ↔ 1 ∈ C ∧ 2 ∈ C := by
  let D := short C
  have heq := locality (same_rule C)
  have ha : AP1 C 1 1 ↔ AP1 D 1 1 := by
    unfold AP1
    apply forall_congr'
    intro i
    have hi := i.isLt
    rw [heq _ (by omega), heq _ (by omega)]
  have hb : AP2 C 1 1 := by
    intro g
    have hz : grundy C 1 = 0 := by
      rw [locality (C:=C) (D:=[]) (N:=1) (fun _ _ _ => by omega) 1 (by decide), compute]
      decide
    change g ∈ [grundy C 1] ↔ g < 1
    simp [hz]
  rw [ha, and_iff_left hb]
  change AP1 (short C) 1 1 ↔ _
  by_cases h1 : 1 ∈ C <;> by_cases h2 : 2 ∈ C <;> by_cases h3 : 3 ∈ C <;>
    simp [short,h1,h2,h3] <;> simp only [AP1,compute] <;> decide

/-- Condition AP3 distinguishes the presence of cut 3 among rules passing the first two tests. -/
theorem third (C : List ℕ) (h₁ : 1 ∈ C) (h₂ : 2 ∈ C) : AP3 C 1 1 ↔ 3 ∈ C := by
  let D := short C
  have small := locality (same_rule C)
  have rules (c : ℕ) (hp : 0<c) (hc : c<4) :
      c ∈ C.filter (fun c => 2 ≤ c) ↔ c ∈ D.filter (fun c => 2 ≤ c) := by
    simp only [List.mem_filter]
    rw [same_rule C c hp hc]
  have equiv : AP3 C 1 1 ↔ AP3 D 1 1 := by
    unfold AP3
    apply forall_congr'
    intro i
    apply forall_congr'
    intro g
    have hi : i.val=0 := by have := i.isLt; omega
    rw [hi]
    exact ⟨transport (fun c hp hc => (rules c hp hc).mp) (fun x hx => small x hx.le),
           transport (fun c hp hc => (rules c hp hc).mpr) (fun x hx => (small x hx.le).symm)⟩
  rw [equiv]
  change AP3 (short C) 1 1 ↔ _
  by_cases h₃ : 3 ∈ C <;> simp [short,h₁,h₂,h₃] <;> simp only [AP3,computeFun] <;> decide

/-- The implication restricted to the rule-size bound from Theorem 9. -/
def Implication : Prop :=
  ∀ (C : List ℕ) (p t : ℕ), (∀ c ∈ C, 0 < c ∧ c ≤ 4*p) →
    0 < p → 2^t ≤ p → AP1 C p (2^t) → AP2 C p (2^t) → AP3 C p (2^t)

theorem implication_false : ¬ Implication := by
  intro h
  have h12 := (first_two [1,2,4]).mpr (by decide)
  have h3 := h [1,2,4] 1 0 (by intro c hc; simp at hc; rcases hc with rfl | rfl | rfl <;> decide) (by decide) (by decide) h12.1 h12.2
  exact (by decide : 3 ∉ [1,2,4]) ((third [1,2,4] (by decide) (by decide)).mp h3)

/-- Open Problem 3 of Dailly, Duchêne, Larsson and Paris. The optional
minimal-period interpretation also applies to the witness since one is the
least positive integer. -/
def OpenProblem3 : Prop :=
  ∀ (C : List ℕ) (p t : ℕ), C ≠ [] → (∀ c ∈ C, 0 < c) →
    0 < p → 2^t ≤ p → AP1 C p (2^t) → AP2 C p (2^t) → AP3 C p (2^t)

theorem open_problem_three_false : ¬ OpenProblem3 := by
  intro h
  have h12 := (first_two [1,2,4]).mpr (by decide)
  have h3 := h [1,2,4] 1 0 (by decide)
    (by intro c hc; simp at hc; rcases hc with rfl | rfl | rfl <;> decide)
    (by decide) (by decide) h12.1 h12.2
  exact (by decide : 3 ∉ [1,2,4]) ((third [1,2,4] (by decide) (by decide)).mp h3)

theorem fails_next : grundy [1,2,4] 5 = 1 ∧ grundy [1,2,4] 4 = 3 := by simp only [compute]; decide

end CutTest
