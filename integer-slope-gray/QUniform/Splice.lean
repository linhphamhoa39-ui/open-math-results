import QUniform.Basic
import Mathlib.Data.List.Perm.Basic

namespace QUniform

/-- Two words of the same length differing at exactly one position. -/
def oneBit : Word → Word → Bool
  | a::s, b::t => if a = b then oneBit s t else decide (s = t)
  | _, _ => false

abbrev Edge (u v : Word) := oneBit u v = true
abbrev GrayPath (xs : List Word) := ∃ p : List Word, p.Perm xs ∧ p.Chain' Edge

/-- A spanning path through the prescribed interior with both boundary edges. -/
def Between (xs : List Word) (a b : Word) : Prop :=
  ∃ p : List Word, p.Perm xs ∧ (a :: (p ++ [b])).Chain' Edge

theorem edge_symm {u v : Word} (h : Edge u v) : Edge v u := by
  induction u generalizing v with
  | nil => cases v <;> contradiction
  | cons a u ih =>
    cases v with
    | nil => contradiction
    | cons b v =>
      cases a <;> cases b <;> simp [Edge, oneBit] at h ⊢ <;>
        first | exact ih h | exact h.symm

theorem edge_cons (bit : Bool) {u v : Word} (h : Edge u v) :
    Edge (bit::u) (bit::v) := by simpa [Edge,oneBit] using h

theorem edge_pad {u v : Word} (h : Edge u v) (w : Word) : Edge (u++w) (v++w) := by
  induction u generalizing v with
  | nil => cases v <;> contradiction
  | cons a u ih =>
    cases v with
    | nil => contradiction
    | cons b v =>
      cases a <;> cases b <;> simp [Edge,oneBit] at h ⊢ <;>
        first | exact ih h | exact h

namespace Between

theorem perm {xs ys : List Word} {a b : Word} (p : Between xs a b) (h : xs.Perm ys) :
    Between ys a b := by obtain ⟨l,hl,e⟩ := p; exact ⟨l,hl.trans h,e⟩

theorem single {a b : Word} (e : Edge a b) : Between [] a b := by
  exact ⟨[],.nil,by simpa using e⟩

theorem reverse {xs : List Word} {a b : Word} (p : Between xs a b) : Between xs b a := by
  obtain ⟨l,h,e⟩ := p
  refine ⟨l.reverse,(List.reverse_perm _).trans h,?_⟩
  have f := List.chain'_reverse.mpr (e.imp (fun _ _ h => edge_symm h))
  simpa using f

theorem map {xs : List Word} {a b : Word} (p : Between xs a b) (f : Word → Word)
    (hf : ∀ x y, Edge x y → Edge (f x) (f y)) : Between (xs.map f) (f a) (f b) := by
  obtain ⟨l,h,e⟩ := p
  refine ⟨l.map f,h.map f,?_⟩
  simpa using (List.chain'_map f).mpr (e.imp hf)

theorem glue {xs ys : List Word} {a u b : Word} (p : Between xs a u)
    (q : Between ys u b) : Between (xs ++ u::ys) a b := by
  obtain ⟨l,hl,el⟩ := p
  obtain ⟨r,hr,er⟩ := q
  refine ⟨l++u::r,hl.append (hr.cons u),?_⟩
  have h := List.Chain'.append_overlap (l₁:=a::l) (l₂:=[u]) (l₃:=r++[b])
    (by simpa using el) (by simpa using er) (by simp)
  simpa [List.append_assoc] using h

end Between

namespace Splice

variable {α : Type}
abbrev Link (α : Type) := Option Bool × α

/-- A plain edge has empty interior. A marked edge expands to its child path. -/
def slots (t : Option Bool) : List (Sum α Bool) := t.toList.map Sum.inr

def tokens : List (Link α) → List (Sum α Bool)
  | [] => []
  | [(t,_)] => slots t
  | (t,x)::y::ys => slots t ++ [Sum.inl x] ++ tokens (y::ys)

def valid [DecidableEq α] (ok : Option Bool → α → α → Bool) (a b : α) :
    List (Link α) → Bool
  | [] => false
  | [(t,x)] => ok t a x && decide (x=b)
  | (t,x)::y::ys => ok t a x && valid ok x b (y::ys)

def interpret (f : α → Word) (pieces : Bool → List Word) : Sum α Bool → List Word
  | .inl a => [f a]
  | .inr b => pieces b

theorem path [DecidableEq α] (f : α → Word) (pieces : Bool → List Word)
    (ok : Option Bool → α → α → Bool)
    (sound : ∀ t a b, ok t a b = true →
      Between (t.toList.flatMap pieces) (f a) (f b))
    (a b : α) (r : List (Link α)) (hr : valid ok a b r = true) :
    Between ((tokens r).flatMap (interpret f pieces)) (f a) (f b) := by
  match r with
  | [] => contradiction
  | [(t,x)] =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hr
    obtain ⟨hx,rfl⟩ := hr
    cases t <;> simpa [tokens,slots,interpret] using sound _ a x hx
  | (t,x)::y::ys =>
    simp only [valid,Bool.and_eq_true] at hr
    have tail := path f pieces ok sound x b (y::ys) hr.2
    have h := (sound t a x hr.1).glue tail
    cases t <;> simpa [tokens,slots,interpret,List.append_assoc] using h
termination_by r.length

end Splice
end QUniform
