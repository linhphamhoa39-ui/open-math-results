import FibRun.Hamilton.GrayPath

namespace FibRun.Hamilton
open OneGray

/-- A row of blocks whose consecutive copies alternate orientation. -/
theorem alternate {f : ℕ → List ℤ} {A B : ℕ → ℤ} {n : ℕ} (s : ℕ → ℕ) (hn : 0<n)
    (par : ∀ i, 1 ≤ i → s (i+1)%2≠s i%2)
    (tr : ∀ i, 1 ≤ i → i≤n → Trail (f i) (A i) (B i))
    (aa : ∀ i, 1 ≤ i → i<n → BitEdge (A i) (A (i+1)))
    (bb : ∀ i, 1 ≤ i → i<n → BitEdge (B i) (B (i+1))) :
    Trail ((upto n).flatMap (fun i => if s i%2=0 then f i else (f i).reverse))
      (if s 1%2=0 then A 1 else B 1) (if s n%2=0 then B n else A n) := by
  apply Trail.consecutive (a:=fun i => if s i%2=0 then A i else B i) (b:=fun i => if s i%2=0 then B i else A i) hn
  · intro i hl hu; exact (tr i hl hu).inclined _
  · intro i hl hu; have hp := par i hl; split_ifs <;> first | exact aa i hl hu | exact bb i hl hu | omega

/-- The same oriented blocks, listed in decreasing order. -/
theorem alternateDown {f : ℕ → List ℤ} {A B : ℕ → ℤ} {n : ℕ} (hn : 0<n)
    (tr : ∀ i, 1 ≤ i → i≤n → Trail (f i) (A i) (B i))
    (aa : ∀ i, 1 ≤ i → i<n → BitEdge (A i) (A (i+1)))
    (bb : ∀ i, 1 ≤ i → i<n → BitEdge (B i) (B (i+1))) :
    Trail ((upto n).reverse.flatMap (fun i => if i%2=0 then f i else (f i).reverse))
      (if n%2=0 then A n else B n) (A 1) := by
  apply Trail.descending (a:=fun i => if i%2=0 then A i else B i) (b:=fun i => if i%2=0 then B i else A i) hn
  · intro i hl hu; exact (tr i hl hu).inclined _
  · intro i hl hu; split_ifs <;> first | exact bitEdge_symm (aa i hl hu) | exact bitEdge_symm (bb i hl hu) | omega

/-- Interior odd diagonal. Consecutive copies expose the same suffix at the head, second
word and end of the relevant lower-width list. -/
theorem trimmedDiagonal {n : ℕ} (hn : 0<n) (heven : n%2=0)
    (K L : ℕ → List ℤ) (A B C D E : ℕ → ℤ)
    (kt : ∀ j, Trail (K j) (D j) (E j)) (lt : ∀ j, Trail (L j) (A j) (B j))
    (tt : ∀ j, Trail (L j).tail (C j) (B j))
    (head_second : ∀ j, BitEdge (A j) (C j))
    (horizontalHead : ∀ j, BitEdge (A j) (A (j+1)))
    (horizontalSecond : ∀ j, BitEdge (C j) (C (j+1)))
    (horizontalEnd : ∀ j, BitEdge (E j) (E (j+1)))
    (across : ∀ j, BitEdge (B (j+1)) (D j)) :
    Trail (((upto (n+1)).flatMap (fun j => (L j).take 1)) ++
      ((upto n).reverse.flatMap (fun j => if j%2=0 then (L (j+1)).tail++K j else ((L (j+1)).tail++K j).reverse)) ++
      (L 1).tail) (A 1) (B 1) := by
  have heads := Trail.consecutive (f:=fun j => (L j).take 1) (a:=A) (b:=A) (n:=n+1) (by omega)
    (fun i _ _ => (lt i).head_one) (fun i _ _ => horizontalHead i)
  have core := alternateDown (f:=fun j => (L (j+1)).tail++K j) (A:=fun j => C (j+1)) (B:=E) hn
    (fun i _ _ => (tt (i+1)).join (kt i) (across i))
    (fun i _ _ => horizontalSecond (i+1)) (fun i _ _ => horizontalEnd i)
  rw [if_pos heven] at core
  exact (heads.join core (head_second (n+1))).join (tt 1) (bitEdge_symm (horizontalSecond 1))

end FibRun.Hamilton
