import FibRun.IrregularDegree

namespace FibRun.IrregularDegree
open RunCount

private theorem valid_prefix {w : List Bool} (h : Padded w) (p : ℕ) :
    Padded (List.replicate p false ++ w) := by
  induction p with
  | zero => exact h
  | succ p ih => simpa [List.replicate_succ] using Padded.zero ih

theorem valid_label (p : ℕ) (rs : List (ℕ × ℕ)) : Padded (label p rs) := by
  apply valid_prefix
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    obtain ⟨k,e⟩ := r
    simpa [body, List.replicate_add, List.append_assoc] using Padded.block k (valid_prefix ih e)

theorem exists_label {w : List Bool} (h : Padded w) :
    ∃ p rs, w = label p rs := by
  induction h with
  | nil => exact ⟨0,[],rfl⟩
  | zero _ ih =>
    obtain ⟨p,rs,rfl⟩ := ih
    exact ⟨p+1,rs,by simp [label,List.replicate_succ]⟩
  | block k _ ih =>
    obtain ⟨p,rs,rfl⟩ := ih
    refine ⟨0,(k,p)::rs,?_⟩
    simp [label,body,List.replicate_add,List.append_assoc]

private def leading (b : Bool) : List Bool → ℕ
  | [] => 0
  | c::w => if c=b then leading b w + 1 else 0

private theorem leading_rep (b : Bool) (p : ℕ) (w : List Bool) :
    leading b (List.replicate p b ++ w) = p + leading b w := by
  induction p with
  | zero => simp
  | succ p ih => simp [List.replicate_succ,leading,ih,Nat.succ_add]

private theorem initial_zeros (xs : List (ℕ × ℕ)) : leading false (body xs) = 0 := by
  cases xs with
  | nil => rfl
  | cons x xs => obtain ⟨k,e⟩ := x; simp [body,List.replicate_succ,leading]

private theorem ones_in_block (k e : ℕ) (xs : List (ℕ × ℕ)) :
    leading true (body ((k,e)::xs)) = k+1 := by
  simp only [body,List.append_assoc,leading_rep]
  rw [show k+2+e = (k+1+e)+1 by omega]
  simp [List.replicate_succ,leading]

private theorem body_injective {xs ys : List (ℕ × ℕ)} (h : body xs = body ys) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      obtain ⟨k,e⟩ := y
      have g := congrArg (leading true) h
      rw [ones_in_block] at g
      exact False.elim (by change 0 = k+1 at g; omega)
  | cons x xs ih =>
    obtain ⟨k,e⟩ := x
    cases ys with
    | nil =>
      have g := congrArg (leading true) h
      rw [ones_in_block] at g
      exact False.elim (by change k+1 = 0 at g; omega)
    | cons y ys =>
      obtain ⟨k',e'⟩ := y
      have g := congrArg (leading true) h
      simp only [ones_in_block] at g
      have : k'=k := by omega
      subst k'
      simp only [body,List.append_assoc] at h
      have hzero := List.append_cancel_left h
      have gz := congrArg (leading false) hzero
      simp only [leading_rep,initial_zeros,Nat.add_zero] at gz
      have : e'=e := by omega
      subst e'
      rw [ih (List.append_cancel_left hzero)]

theorem label_injective {p q : ℕ} {xs ys : List (ℕ × ℕ)} (h : label p xs = label q ys) :
    p=q ∧ xs=ys := by
  have g := congrArg (leading false) h
  simp only [label,leading_rep,initial_zeros,Nat.add_zero] at g
  subst q
  exact ⟨rfl,body_injective (List.append_cancel_left h)⟩

private theorem short_or_padded {w : List Bool} (h : Padded w) :
    w=[] ∨ w=[false] ∨ ∃ v, w=v++[false,false] := by
  induction h with
  | nil => exact Or.inl rfl
  | zero h ih =>
    rcases ih with rfl | rfl | ⟨v,rfl⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨[],rfl⟩)
    · exact .inr (.inr ⟨false::v,rfl⟩)
  | block n _ ih =>
    right; right
    rcases ih with rfl | rfl | ⟨v,rfl⟩
    · refine ⟨List.replicate (n+1) true ++ List.replicate n false,?_⟩
      rw [List.replicate_add n 2 false]; simp [List.append_assoc]
    · refine ⟨List.replicate (n+1) true ++ List.replicate (n+1) false,?_⟩
      rw [show n+2 = (n+1)+1 by omega,List.replicate_add (n+1) 1 false]
      simp [List.append_assoc]
    · exact ⟨(List.replicate (n+1) true ++ List.replicate (n+2) false) ++ v, by simp [List.append_assoc]⟩

def visible (u : List Bool) := u.take (u.length-2)

@[simp] theorem visible_pad (w : List Bool) : visible (w++[false,false]) = w := by
  simp [visible]

theorem pad_visible {w : List Bool} (h : Padded w) (l : 2≤w.length) :
    visible w ++ [false,false] = w := by
  rcases short_or_padded h with rfl | rfl | ⟨v,rfl⟩
  · contradiction
  · contradiction
  · simp

end FibRun.IrregularDegree
