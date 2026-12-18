import FibRun.Hamilton.Rows

namespace FibRun.Hamilton
open OneGray

lemma uptoSum_congr {n : ℕ} {f g : ℕ → ℤ} (h : ∀ j, 1 ≤ j → j≤n → f j=g j) :
    uptoSum n f=uptoSum n g := by
  induction n with
  | zero => simp
  | succ n ih => rw [uptoSum_succ,uptoSum_succ,ih (fun _ h₁ h₂ => h _ h₁ (by omega)),h _ (by omega) (by omega)]

lemma uptoSum_zeros {n : ℕ} {f : ℕ → ℤ} (h : ∀ j, 1 ≤ j → j≤n → f j=0) : uptoSum n f=0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [uptoSum_succ,ih (fun _ h₁ h₂ => h _ h₁ (by omega)),h _ (by omega) (by omega),add_zero]

lemma uptoSum_single {n q : ℕ} {f : ℕ → ℤ} (hq : 1≤q) (hn : q≤n)
    (h : ∀ j, 1 ≤ j → j≤n → j≠q → f j=0) : uptoSum n f=f q := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [uptoSum_succ]; by_cases he : q=n+1
    · rw [uptoSum_zeros (fun _ h₁ h₂ => h _ h₁ (by omega) (by omega)),←he,zero_add]
    · rw [ih (by omega) (fun _ h₁ h₂ h₃ => h _ h₁ (by omega) h₃),h (n+1) (by omega) (by omega) (by omega),add_zero]

lemma rangeSum_eq (m : ℕ) (f : ℕ → ℤ) : ((List.range (m+1)).map f).sum=f 0+uptoSum m f := by
  induction m with
  | zero => simp [List.range_succ]
  | succ m ih => rw [List.range_succ,List.map_append,List.sum_append,ih,uptoSum_succ]; simp; ring

lemma filteredSum (p : ℕ → Bool) (l : List ℕ) (f : ℕ → ℤ) :
    ((l.filter p).map f).sum=(l.map (fun r => if p r then f r else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases ha : p a=true <;> simp [ha,ih]

private lemma paired (m : ℕ) (f : ℕ → ℤ) (hz : f 0=0) (ho : f 1=0) :
    uptoSum m (fun r => if 3≤r ∧ r%2=1 then f (r-1)+f r else 0)=
      uptoSum m f-(if m%2=0 then f m else 0) := by
  induction m with
  | zero => simp [hz]
  | succ m ih =>
    rw [uptoSum_succ,uptoSum_succ,ih]
    simp only [Nat.add_sub_cancel]
    by_cases h : m=0
    · subst m; simp [hz,ho]
    · split_ifs <;> omega

/-- Odd pivots contain an even-odd pair of rows; the last even width is the sole bonus. -/
theorem combine_rows {m : ℕ} (hm : 4≤m) (f : ℕ → ℤ) (one : ℤ) (hz : f 0=0) (ho : f 1=0) :
    uptoSum m (fun r => if 3≤r ∧ r%2=1 then f (r-1)+f r+
      (if r=m-1 then f m-(if m%4=0 then one else 0) else 0) else 0) +
      (if m%4=0 then one else 0) = uptoSum m f := by
  let b := (if m%4=0 then one else 0)
  let g := fun r => if 3≤r ∧ r%2=1 ∧ r=m-1 then f m-b else 0
  have splitRows : uptoSum m (fun r => if 3≤r ∧ r%2=1 then f (r-1)+f r+
      (if r=m-1 then f m-b else 0) else 0) =
      uptoSum m (fun r => if 3≤r ∧ r%2=1 then f (r-1)+f r else 0)+uptoSum m g := by
    rw [←uptoSum_add]; apply uptoSum_congr; intro j h₁ h₂; dsimp [g]; split_ifs <;> omega
  change _+b=_
  rw [splitRows,paired m f hz ho]
  by_cases par : m%2=0
  · have he := uptoSum_single (f:=g) (q:=m-1) (n:=m) (by omega) (by omega) (by
      intro j _ _ hj; simp [g,hj])
    rw [he,if_pos par]; dsimp [g]; rw [if_pos (by omega)]; ring
  · rw [if_neg par,uptoSum_zeros (f:=g) (n:=m) (by intro j _ _; simp [g,show ¬(3≤j ∧ j%2=1 ∧ j=m-1) by omega])]
    dsimp [b]; rw [if_neg (by omega)]; ring

end FibRun.Hamilton
