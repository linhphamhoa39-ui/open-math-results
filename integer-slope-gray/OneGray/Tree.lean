import Std.Tactic

namespace OneGray

/-- Immutable binary nodes. A reference pairs a node with one direction bit. -/
inductive Tree where
  | leaf (delta : Int)
  | node (left : Tree) (leftRev : Bool) (right : Tree) (rightRev : Bool)
  deriving Inhabited

abbrev Ref := Tree × Bool
abbrev Stream := Option Ref

def turn (dir : Bool) (s : List Int) : List Int :=
  if dir then s.reverse.map (- ·) else s

@[simp] theorem turn_false (s : List Int) : turn false s = s := rfl
@[simp] theorem turn_true (s : List Int) : turn true s = s.reverse.map (- ·) := rfl

theorem turn_append (a b : List Int) :
    turn true (a++b) = turn true b ++ turn true a := by simp

@[simp] theorem turn_twice (s : List Int) : turn true (turn true s) = s := by
  simp [List.map_reverse, List.map_map, Function.comp_def]

theorem turn_switch (s : List Int) (d : Bool) : turn (!d) s=turn true (turn d s) := by
  cases d
  · rfl
  · exact (turn_twice s).symm

def Tree.values : Tree → List Int
  | .leaf d => [d]
  | .node l a r b => turn a l.values ++ turn b r.values

def values : Stream → List Int
  | none => []
  | some (t,dir) => turn dir t.values

def reverse : Stream → Stream
  | none => none
  | some (t,dir) => some (t,!dir)

theorem values_reverse (s : Stream) : values (reverse s) = turn true (values s) := by
  cases s with
  | none => rfl
  | some r => obtain ⟨t,d⟩ := r; exact turn_switch _ _

def atom (delta : Int) : Stream := some (.leaf delta,false)

def join : Stream → Stream → Stream
  | none, y => y
  | x, none => x
  | some (l,a), some (r,b) => some (.node l a r b,false)

theorem values_join (x y : Stream) : values (join x y)=values x++values y := by
  cases x <;> cases y <;> simp [join, values, Tree.values]

def Tree.height : Tree → Nat
  | .leaf _ => 1
  | .node l _ r _ => max l.height r.height + 1

def height : Stream → Nat
  | none => 0
  | some (t,_) => t.height

theorem height_join (x y : Stream) : height (join x y) ≤ max (height x) (height y)+1 := by
  cases x <;> cases y <;> simp [height,join,Tree.height]

/-- Delete one terminal while retaining the off-path subtrees by reference. -/
def pop : Tree → Bool → Int × Stream
  | .leaf d, dir => (if dir then -d else d, none)
  | .node l a r b, false =>
    let (d,rest) := pop l a
    (d,join rest (some (r,b)))
  | .node l a r b, true =>
    let (d,rest) := pop r (!b)
    (d,join rest (some (l,!a)))

theorem pop_values (t : Tree) (dir : Bool) :
    turn dir t.values = (pop t dir).1 :: values (pop t dir).2 := by
  induction t generalizing dir with
  | leaf d => cases dir <;> simp [Tree.values,pop,values]
  | node l a r b il ir =>
    cases dir
    · change turn a l.values ++ turn b r.values =
        (pop l a).1 :: values (join (pop l a).2 (some (r,b)))
      rw [values_join,il a]
      rfl
    · rw [Tree.values,turn_append, ← turn_switch, ← turn_switch]
      change turn (!b) r.values ++ turn (!a) l.values =
        (pop r (!b)).1 :: values (join (pop r (!b)).2 (some (l,!a)))
      rw [values_join,ir (!b)]
      rfl

theorem pop_height (t : Tree) (dir : Bool) : height (pop t dir).2 ≤ t.height := by
  induction t generalizing dir with
  | leaf d => cases dir <;> simp [pop,height,Tree.height]
  | node l a r b il ir =>
    cases dir
    · apply Nat.le_trans (height_join _ _)
      change max (height (pop l a).2) r.height + 1 ≤ max l.height r.height + 1
      have := il a
      omega
    · apply Nat.le_trans (height_join _ _)
      change max (height (pop r (!b)).2) l.height + 1 ≤ max l.height r.height + 1
      have := ir (!b)
      omega

/-- Number of inspected nodes. At most one new binary node is allocated at
each inspected internal node. Moves into the sibling are reference copies. -/
def popCost : Tree → Bool → Nat
  | .leaf _, _ => 1
  | .node l a _ _, false => 1+popCost l a
  | .node _ _ r b, true => 1+popCost r (!b)

theorem popCost_le_height (t : Tree) (dir : Bool) : popCost t dir ≤ t.height := by
  induction t generalizing dir with
  | leaf d => cases dir <;> simp [popCost,Tree.height]
  | node l a r b il ir =>
    cases dir <;> simp only [popCost,Tree.height]
    · have := il a
      omega
    · have := ir (!b)
      omega

def Tree.leaves : Tree → Nat
  | .leaf _ => 1
  | .node l _ r _ => l.leaves+r.leaves

def Tree.visits : Tree → Nat
  | .leaf _ => 1
  | .node l _ r _ => 1+l.visits+r.visits

theorem traversal_work (t : Tree) : t.visits+1=2*t.leaves := by
  induction t with
  | leaf d => rfl
  | node l a r b il ir => simp only [Tree.visits,Tree.leaves]; omega

theorem length_values (t : Tree) : t.values.length=t.leaves := by
  induction t with
  | leaf d => rfl
  | node l a r b il ir => cases a <;> cases b <;> simp [Tree.values,Tree.leaves,il,ir]

end OneGray
