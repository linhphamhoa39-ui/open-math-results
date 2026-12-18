import FibRun.IrregularLocal

namespace FibRun.IrregularSeries
open IrregularDegree

inductive Tag where
  | single
  | first (k : ℕ)
  | last (k : ℕ)
  deriving DecidableEq

def Tag.core : Tag → ℕ
  | .single => 1
  | .first k | .last k => 2*k+3

def Tag.side : Tag → IrregularDegree.End
  | .single => .single
  | .first _ => .first
  | .last _ => .last

def Tag.extra : Tag → ℕ
  | .single => 0
  | .first k | .last k => k

def blocks : List Run → ℕ
  | [] => 0
  | (k,e)::xs => 2*k+3+e+blocks xs

def flank : Left → ℕ
  | .initial => 0
  | .later p xs k => p+blocks xs+(2*k+3)

structure Mark where
  left : Left
  p : ℕ
  e : ℕ
  tag : Tag
  right : List Run

def Mark.dimension (m : Mark) := flank m.left + m.p + m.e + m.tag.core + blocks m.right
def Mark.imbalance (m : Mark) := delta m.tag.side m.left.before (nextGap m.right) m.p m.e m.tag.extra

end FibRun.IrregularSeries
