import OneGray.Tree

namespace OneGray

structure Summary (α : Type) where
  first : Int
  last : Int
  flips : α
  deriving Repr

abbrev Result (α : Type) := Option (Summary α)

def finish (x : Int) : List Int → Int
  | [] => x
  | y::ys => finish y ys

def differences (x : Int) : List Int → List Int
  | [] => []
  | y::ys => (y-x)::differences y ys

def observe : List Int → Result (List Int)
  | [] => none
  | x::xs => some ⟨x,finish x xs,differences x xs⟩

def flatten : Result Stream → Result (List Int) :=
  Option.map fun s => ⟨s.first,s.last,values s.flips⟩

def merge (x y : Result Stream) : Result Stream := match x,y with
  | none, z | z, none => z
  | some a, some b => some ⟨a.first,b.last,join (join a.flips (atom (b.first-a.last))) b.flips⟩

def mergeLists (x y : Result (List Int)) : Result (List Int) := match x,y with
  | none,z | z,none => z
  | some a,some b => some ⟨a.first,b.last,a.flips++(b.first-a.last)::b.flips⟩

theorem flatten_merge (x y : Result Stream) :
    flatten (merge x y)=mergeLists (flatten x) (flatten y) := by
  have atom_values (d : Int) : values (atom d)=[d] := rfl
  cases x <;> cases y <;> simp [merge, flatten, mergeLists, values_join, atom_values]

private theorem combined (x : Int) (xs : List Int) (y : Int) (ys : List Int) :
    finish x (xs++y::ys)=finish y ys ∧
       differences x (xs++y::ys)=differences x xs++(y-finish x xs)::differences y ys := by
  induction xs generalizing x with
  | nil => simp [finish,differences]
  | cons z zs ih => obtain ⟨hf,hd⟩ := ih z; simp [finish,differences,hf,hd]

theorem observe_append (x y : List Int) :
    observe (x++y)=mergeLists (observe x) (observe y) := by
  cases x with
  | nil => simp [observe,mergeLists]
  | cons a as =>
    cases y with
    | nil => simp [observe,mergeLists]
    | cons b bs =>
      obtain ⟨h₁,h₂⟩ := combined a as b bs
      simp [observe,mergeLists,h₁,h₂]

def translate {α} (c : Int) : Result α → Result α :=
  Option.map fun s => ⟨c+s.first,c+s.last,s.flips⟩

theorem flatten_translate (c : Int) (s : Result Stream) :
    flatten (translate c s) = translate c (flatten s) := by cases s <;> rfl

private theorem diff_translate (x c : Int) (xs : List Int) :
    finish (c+x) (xs.map (c+·))=c+finish x xs ∧
    differences (c+x) (xs.map (c+·))=differences x xs := by
  induction xs generalizing x with
  | nil => simp [finish,differences]
  | cons z zs ih =>
    obtain ⟨hf,hd⟩ := ih z
    simp [finish,differences,hf,hd,show c+z-(c+x)=z-x by omega]

theorem observe_translate (c : Int) (xs : List Int) :
    observe (xs.map (c+·))=translate c (observe xs) := by
  cases xs with
  | nil => rfl
  | cons x xs => obtain ⟨hf,hd⟩ := diff_translate x c xs; simp [observe,translate,hf,hd]

def reverseSummary {α} (f : α → α) : Result α → Result α :=
  Option.map fun s => ⟨s.last,s.first,f s.flips⟩

theorem flatten_reverse (s : Result Stream) :
    flatten (reverseSummary reverse s)=reverseSummary (turn true) (flatten s) := by
  cases s <;> simp [flatten,reverseSummary,values_reverse]

theorem observe_reverse (xs : List Int) :
    observe xs.reverse = reverseSummary (turn true) (observe xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [observe,reverseSummary,finish,differences]
    | cons y ys =>
      rw [List.reverse_cons,observe_append,ih]
      simp [observe,reverseSummary,mergeLists,finish,differences,show -(y-x)=x-y by omega]

def singleton (x : Int) : Result Stream := some ⟨x,x,none⟩

def headSummary (s : Result Stream) : Result Stream := s.bind (fun a => singleton a.first)

def tailSummary : Result Stream → Result Stream
  | none => none
  | some ⟨_,_,none⟩ => none
  | some ⟨x,y,some (t,dir)⟩ =>
      let (delta,rest) := pop t dir
      some ⟨x+delta,y,rest⟩

theorem head_correct (xs : List Int) (s : Result Stream) (h : flatten s=observe xs) :
    flatten (headSummary s)=observe (xs.take 1) := by
  cases xs with
  | nil => cases s <;> simp_all [observe,flatten,headSummary]
  | cons x xs => cases s <;> simp_all [flatten,headSummary,observe,singleton,values,finish,differences]

theorem tail_correct (xs : List Int) (s : Result Stream) (h : flatten s=observe xs) :
    flatten (tailSummary s)=observe xs.tail := by
  cases xs with
  | nil => cases s <;> simp_all [flatten,observe,tailSummary]
  | cons x xs =>
    cases s with
    | none => simp [flatten,observe] at h
    | some v =>
      obtain ⟨a,b,stream⟩ := v
      simp [flatten,observe] at h
      obtain ⟨ha,hb,he⟩ := h
      subst a b
      cases stream with
      | none => cases xs <;> simp_all [values,differences,flatten,tailSummary,observe]
      | some ref =>
        obtain ⟨t,d⟩ := ref
        change turn d t.values=differences x xs at he
        rw [pop_values] at he
        cases xs with
        | nil => cases he
        | cons z zs =>
          simp only [differences, List.cons.injEq] at he
          obtain ⟨h₁,h₂⟩ := he
          simp [List.tail,flatten,tailSummary,observe,finish,h₁,h₂,show x+(z-x)=z by omega]

/-- One change updates the represented integer by the stored signed difference. -/
def reconstruct (x : Int) : List Int → List Int
  | [] => [x]
  | d::ds => x::reconstruct (x+d) ds

theorem reconstruct_differences (x : Int) (xs : List Int) :
    reconstruct x (differences x xs)=x::xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [differences,reconstruct,show x+(y-x)=y by omega,ih]

end OneGray
