import FibRun.Hamilton.Coverage
import FibRun.Hamilton.BitRelation
import Mathlib.Data.List.Chain

namespace FibRun.Hamilton
open OneGray

/-- A nonempty bit-adjacent list with its ordered endpoints. -/
structure Trail (l : List ℤ) (a b : ℤ) : Prop where
  edges : l.Chain' BitEdge
  head : l.head?=some a
  last : l.getLast?=some b

namespace Trail

theorem single (x : ℤ) : Trail [x] x x := ⟨by simp,rfl,rfl⟩

theorem join {l l' : List ℤ} {a b c d : ℤ} (h : Trail l a b) (g : Trail l' c d) (e : BitEdge b c) :
    Trail (l++l') a d := by
  refine ⟨h.edges.append g.edges ?_,by simp [List.head?_append,h.head],by simp [List.getLast?_append,g.last]⟩
  simpa [h.last,g.head] using e

theorem rev {l : List ℤ} {a b : ℤ} (h : Trail l a b) : Trail l.reverse b a := by
  refine ⟨List.chain'_reverse.mpr (h.edges.imp (fun _ _ he => bitEdge_symm he)),by simpa using h.last,by simpa using h.head⟩

theorem inclined {l : List ℤ} {a b : ℤ} (h : Trail l a b) (i : ℕ) :
    Trail (if i%2=0 then l else l.reverse) (if i%2=0 then a else b) (if i%2=0 then b else a) := by
  split <;> simp_all [h.rev]

theorem translated {l : List ℤ} {a b d : ℤ} (h : Trail l a b)
    (f : ∀ u∈l, ∀ v∈l, BitEdge u v → BitEdge (d+u) (d+v)) :
    Trail (l.map (d+·)) (d+a) (d+b) := by
  refine ⟨(List.chain'_map _).mpr ?_,by simp [h.head],by simp [h.last]⟩
  exact (List.Chain'.iff_mem.mp h.edges).imp (fun u v hv => f _ hv.1 _ hv.2.1 hv.2.2)

theorem head_one {l : List ℤ} {a b : ℤ} (h : Trail l a b) : Trail (l.take 1) a a := by
  cases l with
  | nil => cases h.head
  | cons x xs => have he := h.head; simp at he; subst x; simpa using single a

theorem tail_of_two {l : List ℤ} {a b : ℤ} (h : Trail l a b) (ht : 2≤l.length) :
    ∃ c, BitEdge a c ∧ Trail l.tail c b := by
  cases l with
  | nil => simp at ht
  | cons x xs => cases xs with
    | nil => simp at ht
    | cons y ys =>
      have he := h.head; simp at he; subst x
      exact ⟨y,(List.chain'_cons.mp h.edges).1,⟨(List.chain'_cons.mp h.edges).2,rfl,h.last⟩⟩

/-- Concatenation of groups indexed consecutively from one to `n`. -/
theorem consecutive {f : ℕ → List ℤ} {a b : ℕ → ℤ} {n : ℕ} (hn : 0<n)
    (paths : ∀ i, 1 ≤ i → i≤n → Trail (f i) (a i) (b i))
    (joins : ∀ i, 1 ≤ i → i<n → BitEdge (b i) (a (i+1))) :
    Trail ((upto n).flatMap f) (a 1) (b n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n=0
    · subst n; simpa [upto,List.range_succ] using paths 1 (by decide) (by decide)
    · have hh := ih (by omega) (fun i h₁ h₂ => paths i h₁ (by omega)) (fun i h₁ h₂ => joins i h₁ (by omega))
      have ha := hh.join (paths (n+1) (by omega) (by omega)) (joins n (by omega) (by omega))
      simpa [upto,List.range_succ,List.map_append,List.flatMap_append] using ha

/-- Same concatenation with the block order reversed and each block retaining its own order. -/
theorem descending {f : ℕ → List ℤ} {a b : ℕ → ℤ} {n : ℕ} (hn : 0<n)
    (paths : ∀ i, 1 ≤ i → i≤n → Trail (f i) (a i) (b i))
    (joins : ∀ i, 1 ≤ i → i<n → BitEdge (b (i+1)) (a i)) :
    Trail ((upto n).reverse.flatMap f) (a n) (b 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n=0
    · subst n; simpa [upto,List.range_succ] using paths 1 (by decide) (by decide)
    · have hh := ih (by omega) (fun i h₁ h₂ => paths i h₁ (by omega)) (fun i h₁ h₂ => joins i h₁ (by omega))
      have ha := (paths (n+1) (by omega) (by omega)).join hh (joins n (by omega) (by omega))
      simpa [upto,List.range_succ,List.map_append,List.reverse_append,List.flatMap_append] using ha

end Trail

/-- Repeat the binary pattern 001, ending at the requested length. -/
def V : ℕ → ℕ
  | 0 | 1 | 2 => 0
  | n+3 => 2^n+V n

def deltaFirst (m r : ℕ) : ℤ :=
  let k := m-r
  if r%4=1 then ((2^(k+1)+V (k+1) : ℕ) : ℤ)
  else if r≠3 ∧ m≤r+2 then ((2^(k+1) : ℕ) : ℤ)
  else ((2^k+V (k-1) : ℕ) : ℤ)

def deltaLast (m r : ℕ) : ℤ :=
  let k := m-r
  if r%4=1 ∧ r=m-1 then 1 else ((2^k+V k : ℕ) : ℤ)

theorem literal_parts (z : ℕ → List ℤ) (es : List Expr) :
    (parts es).literal z []=es.flatMap (Expr.literal z []) := by
  suffices hf : ∀ e, (es.foldl Expr.append e).literal z []=e.literal z []++es.flatMap (Expr.literal z []) by
    simpa [parts,Expr.literal] using hf .empty
  induction es with
  | nil => simp
  | cons e es ih => intro a; rw [List.foldl_cons,ih]; simp [Expr.literal,List.append_assoc]

end FibRun.Hamilton
