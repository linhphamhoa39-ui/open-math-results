import FibRun.CountLanguage

namespace FibRun.Cube
open RunCount

/-- Deleting exactly one one-bit without changing length. -/
def downWords : List Bool → List (List Bool)
  | [] => []
  | false::w => (downWords w).map (false::·)
  | true::w => (false::w) :: (downWords w).map (true::·)

/-- Down-degree in the language of fully padded words. -/
def downCount (w : List Bool) := (downWords w).countP (accepts .free)

private def fromState (s : State) (w : List Bool) := (downWords w).countP (accepts s)

private theorem readFalse {s t : State} (h : step s false = some t) (w : List Bool) :
    fromState s (false::w) = fromState t w := by
  simp [fromState, downWords, List.countP_map, Function.comp_def, accepts, h]

private theorem readTrue {s t : State} (h : step s true = some t) (w : List Bool) :
    fromState s (true::w) = fromState t w + (if accepts s (false::w) then 1 else 0) := by
  simp [fromState, downWords, List.countP_map, List.countP_cons, Function.comp_def, accepts, h]

private theorem zerosOut (a : ℕ) (w : List Bool) :
    fromState (.zeros a) (List.replicate (a+1) false ++ w) = downCount w := by
  induction a with
  | zero => exact readFalse (s := .zeros 0) rfl w
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append, readFalse (s := .zeros (a+1)) (t := .zeros a) rfl, ih]

private theorem endOfRun (a : ℕ) (w : List Bool) :
    fromState (.ones a) (List.replicate (a+2) false ++ w) = downCount w := by
  rw [List.replicate_succ, List.cons_append, readFalse (s := .ones a) (t := .zeros a) rfl, zerosOut]

private theorem afterFirst (r a : ℕ) (w : List Bool) :
    fromState (.ones a) (List.replicate r true ++ List.replicate (a+r+2) false ++ w)
      ≤ downCount w + (if r=0 then 0 else 1) := by
  induction r generalizing a with
  | zero => simp [endOfRun]
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append, List.cons_append,
        readTrue (s := .ones a) (t := .ones (a+1)) rfl]
    have h := ih (a+1)
    rw [show a+1+r+2 = a+(r+1)+2 by omega] at h
    cases r with
    | zero =>
      simp only [Nat.add_zero, if_true, Nat.succ_ne_zero, if_false] at h ⊢
      split <;> omega
    | succ r =>
      have hf : accepts (.ones a) (false :: (List.replicate (r+1) true ++
          List.replicate (a+(r+1+1)+2) false ++ w)) = false := by
        simp [List.replicate_succ, accepts, step]
      simp only [hf, Bool.false_eq_true, if_false, Nat.succ_ne_zero, Nat.add_zero] at h ⊢
      exact h

/-- Five times the downward degree is bounded by twice the padded length. -/
theorem downBound {w : List Bool} (h : Padded w) : 5 * downCount w ≤ 2 * w.length := by
  induction h with
  | nil => decide
  | @zero w hp ih =>
    have h0 : downCount (false::w) = downCount w := readFalse (s := .free) (t := .free) rfl w
    rw [h0, List.length_cons]
    omega
  | @block n w hp ih =>
    have h1 := afterFirst n 0 w
    simp only [Nat.zero_add] at h1
    have h2 : downCount (List.replicate (n+1) true ++ List.replicate (n+2) false ++ w) ≤
        fromState (.ones 0) (List.replicate n true ++ List.replicate (n+2) false ++ w) + 1 := by
      unfold downCount
      rw [List.replicate_succ, List.cons_append, List.cons_append]
      change fromState .free (true::_) ≤ _
      rw [readTrue (s := .free) (t := .ones 0) rfl]
      split <;> omega
    simp only [List.length_append, List.length_replicate]
    split at h1 <;> omega

end FibRun.Cube
