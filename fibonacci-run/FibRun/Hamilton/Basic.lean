import OneGray.Dependencies
import FibRun.Hamilton.Language

namespace FibRun.Hamilton
open OneGray

/-- The zero-initial part of the literal BKV Gray list, at its own width. -/
def Z (m : ℕ) := (OneGray.literalState m).z m

@[simp] theorem Z_zero : Z 0=[0] := rfl

private theorem consistent (m k : ℕ) (hk : k≤m) : (literalState m).z k=Z k := by
  induction m with
  | zero =>
    have : k=0 := by omega
    subst k; rfl
  | succ m ih =>
    by_cases he : k=m+1
    · subst k; rfl
    · change (if k=m+1 then _ else (literalState m).z k)=Z k; rw [if_neg he]; exact ih (by omega)

private theorem literal_congr {m : ℕ} {z z' : ℕ → List ℤ} {w w' : List ℤ} {e : Expr}
    (h : available m e) (he : ∀ k<m,z k=z' k) : e.literal z w=e.literal z' w' := by
  induction e with
  | empty | word => rfl
  | previousZ k => exact he k h
  | previousW => contradiction
  | append a b ha hb => exact congrArg₂ List.append (ha h.1) (hb h.2)
  | prepend _ e ih => simp only [Expr.literal,ih h]
  | rev e ih => simp only [Expr.literal,ih h]
  | first e ih => simp only [Expr.literal,ih h]
  | tail e ih => simp only [Expr.literal,ih h]

/-- Each stage can be evaluated directly in the table of all previously published lists. -/
theorem Z_eq {m : ℕ} (hm : 0<m) : Z m=(zeroRule m).literal Z [] := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  change (if n+1=n+1 then _ else _) = _
  rw [if_pos rfl]; exact literal_congr (zero_rules_use_earlier_widths _) (fun k hk => consistent n k (by omega))

end FibRun.Hamilton
