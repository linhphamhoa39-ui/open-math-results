import FibRun.Hamilton.Schedule
import Mathlib.Data.List.Basic

namespace FibRun.Hamilton.Schedule

open Splice

def forwardPort (t : Tag) : Port×Port := (.pivot t,.exit t)
def backwardPort (t : Tag) : Port×Port := (.exit t,.pivot t)

def aPorts (q : ℕ) :=
  [backwardPort .a8,backwardPort .a5] ++ (List.range q).map (fun j=>backwardPort (.a (11+3*j)))

def bTag (q t : ℕ) := Tag.b (12+3*(q-t))

def bPort (q t : ℕ) := if t%4<2 then forwardPort (bTag q t) else backwardPort (bTag q t)

def ascTest (t : ℕ) := decide (t%4=1 ∨ t%4=2)

def ascTimes (q : ℕ) := (List.range q).filter ascTest

def descTimes (q : ℕ) := ((List.range q).filter (fun t=> !ascTest t)).reverse

def ascPorts (q : ℕ) := (ascTimes q).map (bPort q)
def descPorts (q : ℕ) := (descTimes q).map (bPort q)

def corePorts (q : ℕ) :=
  match q%4 with
  | 0 => [backwardPort .f2,forwardPort (.b 12),forwardPort .f1,forwardPort .aLast]
  | 1 => [forwardPort (.b 12),forwardPort .aLast,forwardPort .f2,backwardPort .f1]
  | 2 => [backwardPort .aLast,backwardPort .f1,backwardPort (.b 12)]
  | _ => [backwardPort .aLast,backwardPort (.b 12),backwardPort .f1]

end FibRun.Hamilton.Schedule
