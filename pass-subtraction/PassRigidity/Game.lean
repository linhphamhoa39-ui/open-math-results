import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

namespace PassRigidity

/-- A legal reduction from n to i removes a positive number from the move set. -/
def Pred (S : Set ℕ) (n i : ℕ) : Prop := i<n ∧ n-i∈S

def OptionValue (S : Set ℕ) (f : ℕ → ℕ) (n v : ℕ) : Prop :=
  ∃ i, Pred S n i ∧ f i=v

def PassValue (S : Set ℕ) (g h : ℕ → ℕ) (n v : ℕ) : Prop :=
  OptionValue S h n v ∨ ((∃ i, Pred S n i) ∧ g n=v)

def IsMex (P : ℕ → Prop) (x : ℕ) : Prop := ¬P x ∧ ∀ v<x,P v

structure Solves (S : Set ℕ) (g h : ℕ → ℕ) : Prop where
  ordinary (n : ℕ) : IsMex (OptionValue S g n) (g n)
  available (n : ℕ) : IsMex (PassValue S g h n) (h n)

theorem mex_unique {p : ℕ → Prop} {x y : ℕ} (hx : IsMex p x) (hy : IsMex p y) : x=y := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact hx.1 (hy.2 _ lt)
  · exact hy.1 (hx.2 _ gt)

private theorem missing (s : Finset ℕ) : ∃ n, n ∉ s := by
  refine ⟨s.sup id+1,?_⟩
  intro h
  have := Finset.le_sup (f:=id) h
  change s.sup id+1≤s.sup id at this
  omega

private noncomputable def mex (s : Finset ℕ) := Nat.find (missing s)

private theorem mex_spec (s : Finset ℕ) : IsMex (·∈s) (mex s) :=
  ⟨Nat.find_spec (missing s),fun v hv => by simpa using Nat.find_min (missing s) hv⟩

private noncomputable def successors (S : Set ℕ) (n : ℕ) (f : ∀ i<n,ℕ) : Finset ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n)).filter (fun i => n-i.val∈S)).image (fun i => f i.val i.isLt)

private theorem mem_successors {S : Set ℕ} {n : ℕ} {f : ∀ i<n,ℕ} {v : ℕ} :
    v ∈ successors S n f ↔ ∃ (i : ℕ) (hi : i<n), n-i∈S ∧ f i hi = v := by
  classical
  simp only [successors,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,hv⟩; exact ⟨i.val,i.isLt,hi,hv⟩
  · rintro ⟨i,hi,hs,hv⟩; exact ⟨⟨i,hi⟩,hs,hv⟩

private noncomputable def step (S : Set ℕ) (extra : Option (ℕ → ℕ))
    (n : ℕ) (rec : ∀ i<n,ℕ) : ℕ := by
  classical
  let s := successors S n rec
  exact mex (match extra with
    | none => s
    | some g => if ∃ i, Pred S n i then insert (g n) s else s)

private noncomputable def value (S : Set ℕ) (extra : Option (ℕ → ℕ)) (n : ℕ) : ℕ :=
  Nat.strongRecOn' (P := fun _ => ℕ) n (step S extra)

noncomputable def ordinary (S : Set ℕ) := value S none
noncomputable def available (S : Set ℕ) := value S (some (ordinary S))

private theorem value_unfold (S : Set ℕ) (ex : Option (ℕ → ℕ)) (n : ℕ) :
    value S ex n=step S ex n (fun i _ => value S ex i) := by
  exact Nat.strongRecOn'_beta

private theorem mem_actual {S : Set ℕ} {f : ℕ → ℕ} {n v : ℕ} :
    v ∈ successors S n (fun i _ => f i) ↔ OptionValue S f n v := by
  rw [mem_successors]
  constructor
  · rintro ⟨i,hi,hs,hv⟩; exact ⟨i,⟨hi,hs⟩,hv⟩
  · rintro ⟨i,⟨hi,hs⟩,hv⟩; exact ⟨i,hi,hs,hv⟩

theorem game_solves (S : Set ℕ) : Solves S (ordinary S) (available S) := by
  classical
  constructor
  · intro n
    have hl : ordinary S n = mex (successors S n (fun i _ => ordinary S i)) := value_unfold S none n
    rw [hl]
    have h : OptionValue S (ordinary S) n = (fun x => x∈successors S n (fun i _ => ordinary S i)) :=
      funext (fun _ => propext mem_actual.symm)
    rw [h]; exact mex_spec _
  · intro n
    let s := successors S n (fun i _ => available S i)
    have hm : ∀ v, v∈s ↔ OptionValue S (available S) n v := fun _ => mem_actual
    have hl := value_unfold S (some (ordinary S)) n
    change available S n = mex (if ∃ i, Pred S n i then insert (ordinary S n) s else s) at hl
    rw [hl]
    by_cases a : ∃ i, Pred S n i
    · rw [if_pos a]
      have h : (fun x => x∈insert (ordinary S n) s) = PassValue S (ordinary S) (available S) n := by
        funext x; apply propext; simp [PassValue,a,hm,or_comm,eq_comm]
      rw [←h]; exact mex_spec _
    · rw [if_neg a]
      have h : (fun x => x∈s) = PassValue S (ordinary S) (available S) n := by
        funext x; apply propext; simp [PassValue,a,hm]
      rw [←h]; exact mex_spec _

theorem solves_unique {S : Set ℕ} {g h g' h' : ℕ → ℕ} (u : Solves S g h) (v : Solves S g' h') :
    g=g' ∧ h=h' := by
  suffices H : ∀ n,g n=g' n ∧ h n=h' n from ⟨funext (fun n => (H n).1),funext (fun n => (H n).2)⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have changeOption {f₁ f₂ : ℕ → ℕ} (hf : ∀ i<n,f₁ i=f₂ i) : OptionValue S f₁ n=OptionValue S f₂ n := by
      funext j; apply propext; constructor
      · rintro ⟨i,hi,rfl⟩; exact ⟨i,hi,(hf i hi.1).symm⟩
      · rintro ⟨i,hi,rfl⟩; exact ⟨i,hi,hf i hi.1⟩
    have hg := changeOption (f₁:=g) (f₂:=g') (fun i hi => (ih i hi).1)
    have he := mex_unique (u.ordinary n) (hg ▸ v.ordinary n)
    have hh := changeOption (f₁:=h) (f₂:=h') (fun i hi => (ih i hi).2)
    have hpass : PassValue S g h n=PassValue S g' h' n := by funext j; simp [PassValue,hh,he]
    exact ⟨he,mex_unique (u.available n) (hpass ▸ v.available n)⟩

end PassRigidity
