import Mathlib.Data.List.Chain
import Mathlib.Data.List.Perm.Basic

namespace QGray

abbrev Word := List Bool

inductive State where | o (capacity : ℕ) | z (zeros : ℕ)
  deriving Repr, DecidableEq

/-- The four labels refer to the high and low bits, in that order. -/
inductive Digit where | d0 | d1 | d2 | d3
  deriving Repr, DecidableEq
open Digit

def put : Digit → Word → Word
  | d0,w => false::false::w
  | d1,w => false::true::w
  | d2,w => true::false::w
  | d3,w => true::true::w

def differs : Word → Word → Bool
  | a::u,b::v => if a=b then differs u v else decide (u=v)
  | _,_ => false

abbrev Adj (u v : Word) := differs u v=true

theorem adj_symm {u v : Word} (h : Adj u v) : Adj v u := by
  induction u generalizing v with
  | nil => cases v <;> contradiction
  | cons a u ih =>
    cases v with
    | nil => contradiction
    | cons b v => cases a <;> cases b <;> simp [Adj,differs] at h ⊢ <;> first | exact ih h | exact h.symm

theorem adj_prefix (d : Digit) {u v : Word} (h : Adj u v) : Adj (put d u) (put d v) := by
  cases d <;> simpa [put,Adj,differs] using h

def square (p t : Digit) := Adj (put p []) (put t [])

theorem adj_across {d e : Digit} (h : square d e) (u : Word) : Adj (put d u) (put e u) := by
  cases d <;> cases e <;> simp_all [square,Adj,put,differs]

def children : State → List (Digit × State)
  | .o c => [(d0,.z 2),(d1,.o 0)] ++
      (if 1≤c then [(d2,.z 1)] else []) ++ (if 2≤c then [(d3,.o (c-2))] else [])
  | .z a => [(d0,.z (a+2)),(d1,.o (2*a)),(d2,.z 1)] ++
      (if 2≤a then [(d3,.o (2*a-3))] else [])

def family (s : State) : ℕ → List Word
  | 0 => [[]]
  | k+1 => (children s).flatMap (fun p=>(family p.2 k).map (put p.1))

/-- A spanning one-bit path with the given first and last words. -/
structure Visits (xs : List Word) (u v : Word) : Prop where
  exists_list : ∃ ls : List Word, ls.Perm xs ∧ ls.Chain' Adj ∧ ls.head?=some u ∧ ls.getLast?=some v

abbrev Route (s : State) (k : ℕ) := Visits (family s k)

namespace Visits

theorem perm {xs ys : List Word} {u v : Word} (p : Visits xs u v) (e : xs.Perm ys) : Visits ys u v := by
  obtain ⟨l,h,a,b,c⟩ := p.exists_list
  exact ⟨l,h.trans e,a,b,c⟩

theorem rev {xs : List Word} {u v : Word} (p : Visits xs u v) : Visits xs v u := by
  obtain ⟨l,h,a,b,c⟩ := p.exists_list
  exact ⟨l.reverse,(List.reverse_perm _).trans h,List.chain'_reverse.mpr (a.imp (fun _ _ e=>adj_symm e)),
    by simpa using c,by simpa using b⟩

theorem map {xs : List Word} {u v : Word} (f : Word → Word)
    (pres : ∀ a b,Adj a b → Adj (f a) (f b)) (p : Visits xs u v) :
    Visits (xs.map f) (f u) (f v) := by
  obtain ⟨l,h,a,b,c⟩ := p.exists_list
  exact ⟨l.map f,h.map _,(List.chain'_map f).mpr (a.imp pres),by simp [b],by simp [c]⟩

theorem append {xs ys : List Word} {a b c d : Word} (p : Visits xs a b) (q : Visits ys c d)
    (h : Adj b c) : Visits (xs++ys) a d := by
  obtain ⟨l,hp,hl,l₁,l₂⟩ := p.exists_list
  obtain ⟨s,hq,hs,s₁,s₂⟩ := q.exists_list
  refine ⟨l++s,hp.append hq,hl.append hs ?_,by simp [List.head?_append,l₁],by simp [List.getLast?_append,s₂]⟩
  simpa [l₂,s₁] using h

theorem pref {xs : List Word} {u v : Word} (d : Digit) (p : Visits xs u v) :
    Visits (xs.map (put d)) (put d u) (put d v) :=
  p.map _ (fun _ _ h=>adj_prefix d h)

end Visits

def E : ℕ → Word | 0 => [] | k+1 => put d1 (E k)
def F : ℕ → Word | 0 => [] | k+1 => put d2 (E k)
def G : ℕ → Word | 0 => [] | k+1 => put d0 (F k)
def D : ℕ → Word | 0 => [] | k+1 => put d3 (E k)
def H : ℕ → Word | 0 => [] | k+1 => put d0 (D k)
def T : ℕ → Word | 0 => [] | k+1 => put d3 (G k)

end QGray
