import Mathlib.Tactic

namespace FibRun.Hamilton.Splice

variable {α : Type*}

/-- A nonempty, ordered collection of oriented cuts. The surviving intervals
connect the exit port of each cut to the entrance port of the next. -/
inductive Strip (α : Type*) where
  | cut (enter exit : α)
  | append (a b : Strip α)
  deriving Repr

namespace Strip

def first : Strip α → α
  | .cut p _ => p
  | .append a _ => first a

def last : Strip α → α
  | .cut _ q => q
  | .append _ b => last b

/-- All internal interval connections preserve the chosen two-coloring. -/
def compatible (c : α → Bool) : Strip α → Prop
  | .cut _ _ => True
  | .append a b => compatible c a ∧ c a.last = c b.first ∧ compatible c b

def all (P : α → Prop) : Strip α → Prop
  | .cut p q => P p ∧ P q
  | .append a b => all P a ∧ all P b

theorem all_first {P : α → Prop} {s : Strip α} (h : s.all P) : P s.first := by
  induction s with
  | cut => exact h.1
  | append a b ih _ => exact ih h.1

theorem all_last {P : α → Prop} {s : Strip α} (h : s.all P) : P s.last := by
  induction s with
  | cut => exact h.2
  | append a b _ ih => exact ih h.2

def cuts : Strip α → List (α × α)
  | .cut p q => [(p,q)]
  | .append a b => a.cuts ++ b.cuts

end Strip

/-- The first two strips followed by the distinguished B cut give spatial
order; the other three give temporal order along the A and B sweeps. -/
structure Layout (α : Type*) where
  start : α
  stop : α
  bPivot : α
  bExit : α
  front : Strip α
  middle : Strip α
  aPrefix : Strip α
  aSuffix : Strip α
  bSuffix : Strip α

namespace Layout

/-- Contract the terminal path joining the last middle port to the first B
suffix pivot through the distinguished cut and the end of the old Gray path. -/
def wired (d : Layout α) (c : α → Bool) : Prop :=
  d.front.compatible c ∧ d.middle.compatible c ∧
  c d.start = c d.front.first ∧ c d.front.last = c d.middle.first ∧
  c d.middle.last = c d.bSuffix.first ∧
  d.aPrefix.compatible c ∧ d.aSuffix.compatible c ∧
  c d.start = c d.aPrefix.first ∧ c d.aPrefix.last = c d.aSuffix.first ∧
  d.bSuffix.compatible c ∧ c d.aSuffix.last = c d.bSuffix.last

def uniform (d : Layout α) (c : α → Bool) : Prop :=
  let P := fun p => c p = c d.start
  d.front.all P ∧ d.middle.all P ∧
    d.aPrefix.all P ∧ d.aSuffix.all P ∧ d.bSuffix.all P

/-- The interval and bridge graph is connected on all active ports. -/
def connected (d : Layout α) : Prop := ∀ c, d.wired c → d.uniform c

end Layout

/-- Pivot and new endpoint of each additional chronological cut. -/
structure Turn (α : Type*) where
  p : α
  e : α

def Turn.pos (a : Turn α) : Strip α := .cut a.p a.e
def Turn.neg (a : Turn α) : Strip α := .cut a.e a.p

/-- The four new cuts of each sweep when the dimension grows by twelve. -/
def extend (d : Layout α) (a b c e i j k l : Turn α) : Layout α := {d with
  front := ((((d.front.append a.neg).append b.neg).append c.neg).append e.neg)
  middle := ((((k.pos.append j.neg).append d.middle).append i.neg).append l.pos)
  aPrefix := ((((d.aPrefix.append a.pos).append b.pos).append c.pos).append e.pos)
  bSuffix := ((((l.pos.append k.pos).append j.pos).append i.pos).append d.bSuffix)}

/-- Locally the larger surgery replaces three disjoint boundary-to-boundary
paths by three paths with exactly the same boundary pairing. This applies to
coincident actual vertices as well as to nondegenerate original intervals. -/
theorem extend_connected (d : Layout α) (a b c e i j k l : Turn α)
    (h : d.connected) : (extend d a b c e i j k l).connected := by
  intro f hf
  simp only [Layout.wired, extend, Strip.compatible, Strip.first, Strip.last,
    Turn.neg, Turn.pos, true_and, and_true] at hf
  have old : d.wired f := by
    unfold Layout.wired
    grind
  have u := h f old
  simp only [Layout.uniform,extend,Strip.all,Turn.neg,Turn.pos] at u ⊢
  have hx0 := Strip.all_last u.1
  have hu0 := Strip.all_last u.2.1
  have hy0 := Strip.all_first u.2.1
  have hf0 := Strip.all_last u.2.2.1

  grind

end FibRun.Hamilton.Splice
