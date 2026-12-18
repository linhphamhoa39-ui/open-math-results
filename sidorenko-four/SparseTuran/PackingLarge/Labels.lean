import Std.Tactic.BVDecide

/-! Fixed four-label interface for the extension of a minimum transversal.
Bit j in a demand requests an intersection with triple j. -/
namespace SparseTuran.PackingLarge

structure Four (α : Type) where
  a : α
  b : α
  c : α
  d : α
  deriving DecidableEq

def Four.map (f : α → β) (x : Four α) : Four β := ⟨f x.a,f x.b,f x.c,f x.d⟩

def Four.zip (f : α → β → γ) (x : Four α) (y : Four β) : Four γ :=
  ⟨f x.a y.a,f x.b y.b,f x.c y.c,f x.d y.d⟩

abbrev Counts := Four (BitVec 4)
abbrev Demand := BitVec 4

def wt (x : BitVec w) : Nat → BitVec 4
  | 0 => 0
  | n+1 => wt x n + (if x.getLsbD n then 1 else 0)

def counts (x : Four (BitVec w)) : Counts := x.map (fun a => wt a w)

def atMostThree (n : Counts) : Bool := n.a ≤ 3 && n.b ≤ 3 && n.c ≤ 3 && n.d ≤ 3

def twice (x : Four (BitVec w)) : BitVec w :=
  (x.a &&& x.b) ||| (x.c &&& x.d) ||| ((x.a ||| x.b) &&& (x.c ||| x.d))

def thrice (x : Four (BitVec w)) : BitVec w :=
  ((x.a &&& x.b) &&& (x.c ||| x.d)) ||| ((x.a ||| x.b) &&& (x.c &&& x.d))

def capacity (x : Four (BitVec w)) (cubic : BitVec w) : Bool :=
  decide (thrice x = 0) && decide (twice x &&& cubic = 0)

def needed (t : BitVec w) (x : Four (BitVec w)) : Demand :=
  (if t &&& x.a = 0 then 1 else 0) ||| (if t &&& x.b = 0 then 2 else 0) |||
  (if t &&& x.c = 0 then 4 else 0) ||| (if t &&& x.d = 0 then 8 else 0)

def one (a : BitVec 4) : Bool := a > 0
def two (a b : BitVec 4) : Bool := one a && one b && (a ≥ 2 || b ≥ 2)
def three (a b c : BitVec 4) : Bool :=
  a ≥ 2 && b ≥ 2 && c ≥ 2 && (a ≥ 3 || b ≥ 3 || c ≥ 3)

/-- A demand guaranteed achievable by a product of optimal triangle transversals. -/
def good (n : Counts) (s : Demand) : Bool :=
  if s = 0 then true else
  if s = 1 then one n.a else
  if s = 2 then one n.b else
  if s = 3 then two n.a n.b else
  if s = 4 then one n.c else
  if s = 5 then two n.a n.c else
  if s = 6 then two n.b n.c else
  if s = 7 then three n.a n.b n.c else
  if s = 8 then one n.d else
  if s = 9 then two n.a n.d else
  if s = 10 then two n.b n.d else
  if s = 11 then three n.a n.b n.d else
  if s = 12 then two n.c n.d else
  if s = 13 then three n.a n.c n.d else
  if s = 14 then three n.b n.c n.d else
  false

def triTrans : List (BitVec 6) := [5,6,9,10,17,18,20,24,33,34,36,40]

def coreTrans : List (BitVec 9) := [35,37,38,41,42,49,50,67,69,70,73,74,81,82,131,133,134,137,138,145,146,164,168,176,196,200,208,259,261,262,265,266,273,274,292,296,304,324,328,336]

def remainder (n : Counts) : Counts := n.map (fun i => 3 - i)

/-- A triangle choice hits the requested labels. -/
def hits (s : Demand) (x : Four (BitVec w)) (t : BitVec w) : Bool :=
  decide (needed t x &&& s = 0)

end SparseTuran.PackingLarge
