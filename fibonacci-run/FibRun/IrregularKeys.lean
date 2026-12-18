import FibRun.IrregularMark

namespace FibRun.IrregularSeries
open IrregularDegree

abbrev Key := Fin 3 × Fin 3 × Fin 3 × Fin 5 × Fin 3

def leftKey : Fin 3 → Option ℕ | 0 => none | 1 => some 0 | 2 => some 1
def rightKey : Fin 3 → ℕ | 0 => 0 | 1 => 0 | 2 => 1
def tagKey : Fin 5 → Tag | 0 => .single | 1 => .first 0 | 2 => .last 0 | 3 => .first 1 | 4 => .last 1

def scoreKey (q : Key) :=
  let t := tagKey q.2.2.2.1
  delta t.side (leftKey q.1) (rightKey q.2.2.2.2) q.2.1.val q.2.2.1.val t.extra

end FibRun.IrregularSeries
