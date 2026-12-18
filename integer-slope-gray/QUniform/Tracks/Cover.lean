import QUniform.Splice

namespace QUniform.Tracks

/-- A walk with specified ends. The ambient cover proves it has no repeated vertices. -/
structure Walk (xs : List Word) (a b : Word) : Prop where
  chain : xs.Chain' Edge
  head : xs.head? = some a
  last : xs.getLast? = some b

namespace Walk

theorem rev {xs a b} (h : Walk xs a b) : Walk xs.reverse b a :=
  ⟨List.chain'_reverse.mpr (h.chain.imp (fun _ _ e => edge_symm e)),
   by simpa using h.last, by simpa using h.head⟩

theorem pref {xs a b} (h : Walk xs a b) (p : Bool) :
    Walk (xs.map (p::·)) (p::a) (p::b) :=
  ⟨(List.chain'_map _).mpr (h.chain.imp fun _ _ e => edge_cons p e),
   by simp [h.head], by simp [h.last]⟩

theorem cat {xs ys a b c d} (h : Walk xs a b) (s : Walk ys c d) (e : Edge b c) :
    Walk (xs++ys) a d :=
  ⟨h.chain.append s.chain (by simpa [h.last,s.head] using e),
   by simp [List.head?_append,h.head], by simp [List.getLast?_append,s.last]⟩

end Walk

abbrev Signature (α : Type) := List (α × α)

inductive Cover {α : Type} (word : α → Word) : Signature α → List Word → Prop where
  | nil : Cover word [] []
  | cons {u v ps l rest xs} : Walk l (word u) (word v) → Cover word ps rest →
      (l++rest).Perm xs → Cover word ((u,v)::ps) xs

namespace Cover

variable {α β : Type} {f : α → Word} {g : β → Word}

theorem perm {s xs ys} (h : Cover f s xs) (e : xs.Perm ys) : Cover f s ys := by
  cases h with
  | nil => simpa [e.nil_eq] using (Cover.nil (word:=f))
  | cons p t h => exact .cons p t (h.trans e)

theorem append {s t xs ys} (h : Cover f s xs) (e : Cover f t ys) :
    Cover f (s++t) (xs++ys) := by
  induction h with
  | nil => simpa using e
  | cons p _ h ih => exact .cons p ih (by simpa [List.append_assoc] using h.append_right ys)

theorem pref {s xs} (h : Cover f s xs) (b : Bool) (label : α → β)
    (ok : ∀ x, g (label x) = b :: f x) :
    Cover g (s.map (Prod.map label label)) (xs.map (b::·)) := by
  induction h with
  | nil => exact .nil
  | cons p _ e ih =>
    exact .cons (by simpa [ok] using p.pref b) ih (by simpa using e.map (b::·))

theorem changeLabels {s xs} (h : Cover f s xs) (label : α → β)
    (ok : ∀ x, g (label x) = f x) :
    Cover g (s.map (Prod.map label label)) xs := by
  induction h with
  | nil => exact .nil
  | cons p _ e ih => exact .cons (by simpa [ok] using p) ih e

theorem of_changeLabels {s : Signature α} {xs} (label : α → β)
    (ok : ∀ x, g (label x) = f x) (h : Cover g (s.map (Prod.map label label)) xs) :
    Cover f s xs := by
  induction s generalizing xs with
  | nil => cases h; exact .nil
  | cons p s ih =>
    rcases p with ⟨u,v⟩
    cases h with
    | cons h ht hp => exact .cons (by simpa [ok] using h) (ih ht) hp

theorem single {xs u v} (h : Cover f [(u,v)] xs) : GrayPath xs := by
  cases h with
  | cons a b c => cases b; exact ⟨_,by simpa using c,a.chain⟩

end Cover
end QUniform.Tracks
