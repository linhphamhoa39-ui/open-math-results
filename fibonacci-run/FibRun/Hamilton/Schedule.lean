import FibRun.Hamilton.Splice

namespace FibRun.Hamilton.Schedule
open Splice

/-- Bits in ordinary cuts are numbered from zero at the right. -/
inductive Tag where
  | a8 | a5 | a (bit : ℕ) | aLast
  | b9 | b (bit : ℕ) | f1 | f2
  deriving DecidableEq, Repr

inductive Port where
  | start | stop | pivot (t : Tag) | exit (t : Tag)
  deriving DecidableEq, Repr

def turn (t : Tag) : Turn Port := ⟨.pivot t,.exit t⟩
def pos (t : Tag) := (turn t).pos
def neg (t : Tag) := (turn t).neg

private def row (p : Strip Port) (ps : List (Strip Port)) : Strip Port := ps.foldl .append p

private def fromRows (spatialA spatialMiddle chronoA chronoFinal chronoB : Strip Port) :
    Layout Port :=
  ⟨.start,.stop,.pivot .b9,.exit .b9,spatialA,spatialMiddle,chronoA,chronoFinal,chronoB⟩

/-- The fixed layouts in dimensions 13, 16, 19 and 22 seed all four classes. -/
def base0 := fromRows (row (neg .a8) [neg .a5])
  (row (neg .f2) [pos (.b 12),pos .f1,pos .aLast])
  (row (pos .a8) [pos .a5]) (row (pos .aLast) [pos .f1,pos .f2]) (pos (.b 12))

def base1 := fromRows (row (neg .a8) [neg .a5,neg (.a 11)])
  (row (pos (.b 12)) [pos .aLast,pos .f2,neg .f1,pos (.b 15)])
  (row (pos .a8) [pos .a5,pos (.a 11)]) (row (pos .aLast) [pos .f1,pos .f2])
  (row (pos (.b 15)) [pos (.b 12)])

def base2 := fromRows (row (neg .a8) [neg .a5,neg (.a 11),neg (.a 14)])
  (row (pos (.b 15)) [neg .aLast,neg .f1,neg (.b 12),pos (.b 18)])
  (row (pos .a8) [pos .a5,pos (.a 11),pos (.a 14)]) (row (pos .aLast) [pos .f1])
  (row (pos (.b 18)) [pos (.b 15),pos (.b 12)])

def base3 := fromRows (row (neg .a8) [neg .a5,neg (.a 11),neg (.a 14),neg (.a 17)])
  (row (pos (.b 18)) [neg (.b 15),neg .aLast,neg (.b 12),neg .f1,pos (.b 21)])
  (row (pos .a8) [pos .a5,pos (.a 11),pos (.a 14),pos (.a 17)])
  (row (pos .aLast) [pos .f1]) (row (pos (.b 21)) [pos (.b 18),pos (.b 15),pos (.b 12)])

def grow (n : ℕ) (d : Layout Port) := extend d
  (turn (.a (n-2))) (turn (.a (n+1))) (turn (.a (n+4))) (turn (.a (n+7)))
  (turn (.b (n+2))) (turn (.b (n+5))) (turn (.b (n+8))) (turn (.b (n+11)))

/-- Parameter q represents original graph dimension 13+3q. -/
def diagram : ℕ → Layout Port
  | 0 => base0
  | 1 => base1
  | 2 => base2
  | 3 => base3
  | q+4 => grow (13+3*q) (diagram q)

private theorem base_connected :
    base0.connected ∧ base1.connected ∧ base2.connected ∧ base3.connected := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro f hf <;>
    simp only [base0,base1,base2,base3,fromRows,row,List.foldl_cons,List.foldl_nil,
      pos,neg,turn,Turn.pos,Turn.neg,Layout.wired,Layout.uniform,Strip.compatible,
      Strip.all,Strip.first,Strip.last,true_and,and_true] at hf ⊢ <;> grind

/-- Every member of the uniform schedule yields one connected set of ports,
independently of the distances between successive spatial cuts. -/
theorem diagram_connected : ∀ q, (diagram q).connected
  | 0 => base_connected.1
  | 1 => base_connected.2.1
  | 2 => base_connected.2.2.1
  | 3 => base_connected.2.2.2
  | q+4 => extend_connected _ _ _ _ _ _ _ _ _ (diagram_connected q)

/-- The exact ordered and oriented cuts to locate as a sublist of successive
pairs in the literal BKV order. -/
def spatial (q : ℕ) : List (Port × Port) :=
  let d := diagram q
  d.front.cuts ++ d.middle.cuts ++ [(d.bPivot,d.bExit)]

end FibRun.Hamilton.Schedule
