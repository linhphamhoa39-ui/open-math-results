import FibRun.CountGraph

namespace FibRun.IrregularDegree

open RunCount

abbrev zeroBits (n : ℕ) := List.replicate n false
abbrev oneBits (n : ℕ) := List.replicate n true

/-- Each pair `(k,e)` describes `k+1` ones followed by `k+2+e` zeros. -/
def body : List (ℕ × ℕ) → List Bool
  | [] => []
  | (k,e)::rs => oneBits (k+1) ++ zeroBits (k+2+e) ++ body rs

def label (p : ℕ) (rs : List (ℕ × ℕ)) := zeroBits p ++ body rs

/-- Contributions from the one-runs, with the preceding free-zero count threaded through. -/
def runScore : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 0
  | p, (k,e)::rs =>
    min (k+1) 2 + (e-1) + (if 0<p ∧ 0<e then 1 else 0) + runScore e rs

def score (p : ℕ) (rs : List (ℕ × ℕ)) := p-2 + runScore p rs

/-- Count single-coordinate flips accepted by the automaton, using exactly the supplied suffix. -/
private def D (s : State) (w : List Bool) := (flips w).countP (accepts s)

private def optRead : Option State → List Bool → Bool
  | none, _ => false
  | some s,w => accepts s w

private theorem D_cons (s t : State) (b : Bool) (w : List Bool) (h : step s b = some t) :
    D s (b::w) = D t w + (if optRead (step s (!b)) w then 1 else 0) := by
  have ht : (fun x => accepts s (b::x)) = accepts t := by
    funext x; simp [accepts,h]
  have hf : accepts s ((!b)::w) = optRead (step s (!b)) w := by
    cases he : step s (!b) <;> simp [accepts,optRead,he]
  simp [D,flips,List.countP_map,List.countP_cons,Function.comp_def,ht,hf]

private theorem Z_add (m n : ℕ) : zeroBits (m+n) = zeroBits m ++ zeroBits n := List.replicate_add m n false

theorem read_free_zeros (p : ℕ) (t : List Bool) :
    accepts .free (zeroBits p ++ t) = accepts .free t := by
  induction p with
  | zero => rfl
  | succ p ih => exact ih

theorem read_zeros (j : ℕ) (t : List Bool) :
    accepts (.zeros j) (zeroBits (j+1) ++ t) = accepts .free t := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

private theorem D_zeros (j : ℕ) (t : List Bool) :
    D (.zeros j) (zeroBits (j+1) ++ t) = D .free t := by
  induction j with
  | zero => exact (D_cons _ _ false t rfl).trans (Nat.add_zero _)
  | succ j ih =>
    exact (D_cons _ _ false (zeroBits (j+1) ++ t) rfl).trans ((Nat.add_zero _).trans ih)

theorem read_ones (j r : ℕ) (t : List Bool) :
    accepts (.ones j) (oneBits r ++ t) = accepts (.ones (j+r)) t := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih => simpa [List.replicate_succ,accepts,step,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (j+1)

theorem read_body (rs : List (ℕ × ℕ)) : accepts .free (body rs) = true := by
  induction rs with
  | nil => rfl
  | cons pair rs ih =>
    obtain ⟨k,e⟩ := pair
    change accepts (.ones 0) (oneBits k ++ zeroBits (k+2+e) ++ body rs) = true
    rw [List.append_assoc, read_ones, Nat.zero_add, Z_add (k+2) e, List.append_assoc]
    change accepts (.zeros k) (zeroBits (k+1) ++ (zeroBits e ++ body rs)) = true
    rwa [read_zeros,read_free_zeros]

private theorem body_starts (rs : List (ℕ × ℕ)) : body rs = [] ∨ ∃ w, body rs = true::w := by
  cases rs with
  | nil => exact Or.inl rfl
  | cons pair rs => obtain ⟨k,e⟩ := pair; exact Or.inr ⟨_,rfl⟩

private theorem reject_zeros (j : ℕ) (rs : List (ℕ × ℕ)) :
    accepts (.zeros j) (body rs) = false := by
  rcases body_starts rs with h|⟨w,h⟩ <;> rw [h] <;> cases j <;> rfl

private theorem read_zeros_short (j z : ℕ) (rs : List (ℕ × ℕ)) (h : z ≤ j) :
    accepts (.zeros j) (zeroBits z ++ body rs) = false := by
  induction z generalizing j with
  | zero => exact reject_zeros j rs
  | succ z ih =>
    cases j with
    | zero => omega
    | succ j => exact ih j (by omega)

private theorem read_one_then_zeros (j z : ℕ) (rs : List (ℕ × ℕ)) (hz : 0<z) :
    accepts (.ones j) (zeroBits z ++ body rs) = decide (j+2 ≤ z) := by
  by_cases h : j+2 ≤ z
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd,Z_add (j+2) d,List.append_assoc]
    change accepts (.zeros j) (zeroBits (j+1) ++ (zeroBits d ++ body rs)) = _
    rw [read_zeros,read_free_zeros,read_body]
    simp
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z ≠ 0)
    change accepts (.zeros j) (zeroBits z ++ body rs) = _
    rw [read_zeros_short j z rs (by omega)]
    simp [h]

private def nextExtra : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_,e)::_ => e

private theorem read_before_body (rs : List (ℕ × ℕ)) :
    accepts (.ones 0) (body rs) = decide (0 < nextExtra rs) := by
  cases rs with
  | nil => rfl
  | cons pair rs =>
    obtain ⟨k,e⟩ := pair
    change accepts (.ones 0) ((oneBits (k+1) ++ zeroBits (k+2+e)) ++ body rs) = decide (0<e)
    rw [List.append_assoc,read_ones,Nat.zero_add,read_one_then_zeros _ _ _ (by omega)]
    by_cases h : 0 < e <;> simp [h, show (k+1+2 ≤ k+2+e) ↔ 0<e by omega]

private theorem D_leading (p : ℕ) (rs : List (ℕ × ℕ)) :
    D .free (label p rs) = D .free (body rs) + (p-2) +
      (if 0<p ∧ 0<nextExtra rs then 1 else 0) := by
  induction p with
  | zero => simp [label,zeroBits]
  | succ p ih =>
    change D .free (false::(zeroBits p ++ body rs)) = _
    rw [D_cons .free .free false _ rfl]
    change D .free (label p rs) + (if accepts (.ones 0) (zeroBits p ++ body rs) then 1 else 0) = _
    rw [ih]
    cases p with
    | zero => simp [zeroBits,read_before_body]
    | succ q =>
      rw [read_one_then_zeros _ _ _ (by omega)]
      by_cases h : 0<nextExtra rs <;> simp [h] <;> split <;> omega

private theorem D_ones_end (j e : ℕ) (rs : List (ℕ × ℕ)) :
    D (.ones j) (zeroBits (j+2+e) ++ body rs) =
      D .free (label e rs) + (if 2≤e then 1 else 0) := by
  rw [show j+2+e=(j+1+e)+1 by omega]
  change D (.ones j) (false :: (zeroBits (j+1+e) ++ body rs)) = _
  rw [D_cons (.ones j) (.zeros j) false _ rfl]
  change D (.zeros j) (zeroBits (j+1+e) ++ body rs) +
    (if accepts (.ones (j+1)) (zeroBits (j+1+e) ++ body rs) then 1 else 0) = _
  rw [read_one_then_zeros _ _ _ (by omega), Z_add (j+1) e, List.append_assoc, D_zeros]
  simp only [decide_eq_true_eq, label]
  congr 1
  split <;> split <;> omega

private theorem read_after_last (j e : ℕ) (rs : List (ℕ × ℕ)) :
    accepts (.zeros j) (zeroBits (j+1+2+e) ++ body rs) = true := by
  rw [show j+1+2+e=j+1+(2+e) by omega,Z_add (j+1) (2+e),List.append_assoc,
    read_zeros,read_free_zeros,read_body]

private theorem D_ones_middle (j r e : ℕ) (rs : List (ℕ × ℕ)) :
    D (.ones j) (oneBits r ++ (zeroBits (j+r+2+e) ++ body rs)) =
      D .free (label e rs) + (if 2≤e then 1 else 0) + (if 0<r then 1 else 0) := by
  induction r generalizing j with
  | zero => simpa [oneBits] using D_ones_end j e rs
  | succ r ih =>
    change D (.ones j) (true :: (oneBits r ++ (zeroBits (j+(r+1)+2+e) ++ body rs))) = _
    rw [D_cons (.ones j) (.ones (j+1)) true _ rfl]
    change D (.ones (j+1)) (oneBits r ++ (zeroBits (j+(r+1)+2+e) ++ body rs)) +
      (if accepts (.zeros j) (oneBits r ++ (zeroBits (j+(r+1)+2+e) ++ body rs)) then 1 else 0) = _
    rw [show j+(r+1)+2+e=j+1+r+2+e by omega,ih]
    cases r with
    | zero => simp [oneBits,read_after_last]
    | succ r =>
      have hr : accepts (.zeros j) (oneBits (r+1) ++ (zeroBits (j+1+(r+1)+2+e) ++ body rs)) = false := by
        cases j <;> rfl
      simp [hr]

private theorem read_shorter (k e : ℕ) (rs : List (ℕ × ℕ)) :
    accepts .free (oneBits k ++ (zeroBits (k+2+e) ++ body rs)) = true := by
  cases k with
  | zero => simpa [oneBits,read_free_zeros] using read_body rs
  | succ k =>
    change accepts (.ones 0) (oneBits k ++ (zeroBits _ ++ body rs)) = true
    rw [read_ones,Nat.zero_add,read_one_then_zeros _ _ _ (by omega)]
    simp; omega

private theorem D_body (k e : ℕ) (rs : List (ℕ × ℕ)) :
    D .free (body ((k,e)::rs)) = D .free (label e rs) +
      (if 2≤e then 1 else 0) + min (k+1) 2 := by
  rw [body,List.append_assoc]
  change D .free (true :: (oneBits k ++ (zeroBits (k+2+e) ++ body rs))) = _
  rw [D_cons .free (.ones 0) true _ rfl]
  change D (.ones 0) (oneBits k ++ (zeroBits (k+2+e) ++ body rs)) + (if accepts .free _ then 1 else 0) = _
  have hm := D_ones_middle 0 k e rs
  simp only [Nat.zero_add] at hm
  rw [hm,read_shorter]
  cases k <;> simp [Nat.min_def]

/-- Total single-flip count on the entire padded word. -/
theorem padded_degree_eq_score (p : ℕ) (rs : List (ℕ × ℕ)) :
    (flips (label p rs)).countP (accepts .free) = score p rs := by
  change D .free (label p rs) = _
  induction rs generalizing p with
  | nil => rw [D_leading]; simp [body,D,flips,nextExtra,score,runScore]
  | cons pair rs ih =>
    obtain ⟨k,e⟩ := pair
    rw [D_leading,D_body,ih]
    simp only [score,runScore,nextExtra]
    split <;> split <;> omega

private theorem flips_append (u v : List Bool) :
    flips (u++v) = ((flips u).map (· ++ v)) ++ ((flips v).map (u ++ ·)) := by
  induction u with
  | nil => simp [flips]
  | cons b u ih =>
    simp [flips,ih,List.map_append,List.map_map,Function.comp_def]

private theorem reject_suffix (s : State) (w suffix : List Bool)
    (h : ∀ t, accepts t suffix = false) : accepts s (w ++ suffix) = false := by
  induction w generalizing s with
  | nil => exact h s
  | cons b w ih =>
    cases he : step s b with
    | none => simp [accepts,he]
    | some t => simpa [accepts,he] using ih t

private theorem reject_tf (s : State) : accepts s [true,false] = false := by
  cases s with
  | free | ones => rfl
  | zeros j => cases j <;> rfl

private theorem reject_ft (s : State) : accepts s [false,true] = false := by
  cases s with
  | free => rfl
  | ones j => cases j <;> rfl
  | zeros j => cases j with
    | zero => rfl
    | succ j => cases j <;> rfl

/-- Padding does not change the single-flip count: flipping either of its two zeros is always rejected. -/
theorem visible_degree_eq_padded (w : List Bool) :
    degree w = (flips (w++[false,false])).countP (accepts .free) := by
  rw [flips_append,List.countP_append,List.countP_map,List.countP_map]
  change degree w = degree w + (flips [false,false]).countP _
  have hf : flips [false,false] = [[true,false],[false,true]] := rfl
  simp [hf,List.countP_cons,Function.comp_def,reject_suffix _ _ _ reject_tf,
    reject_suffix _ _ _ reject_ft]

theorem degree_eq_score {w : List Bool} {p : ℕ} {rs : List (ℕ × ℕ)}
    (h : w++[false,false] = label p rs) : degree w = score p rs := by
  rw [visible_degree_eq_padded,h,padded_degree_eq_score]

/-- Vertex degree in the literal Hamming-distance-one graph. -/
theorem literal_degree_eq_score {w : List Bool} {p : ℕ} {rs : List (ℕ × ℕ)}
    (h : w++[false,false] = label p rs) : (literalNeighbors w.length w).card = score p rs := by
  rw [literalNeighbors_eq w rfl,card_neighbors,degree_eq_score h]

end FibRun.IrregularDegree
