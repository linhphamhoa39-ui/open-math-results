import FibRun.Hamilton.Schedule
import FibRun.Hamilton.GrayPath

namespace FibRun.Hamilton.Schedule

/-- Prepend h copies of 001 to a suffix of width L in integer encoding.
A longer string of initial zeros has the same numeric value. -/
def tower (L : ℕ) : ℕ → ℕ → ℕ
  | 0,u => u
  | h+1,u => 2^(L+3*h) + tower L h u

def aTail (b : ℕ) : ℕ × ℕ :=
  match b%12 with
  | 11 => (2,3) | 2 => (3,1) | 5 => (1,0) | _ => (0,2)

def bTail (t : ℕ) : ℕ × ℕ :=
  match t%4 with
  | 0 => (72,73) | 1 => (73,72) | 2 => (72,64) | _ => (64,72)

def central (n : ℕ) (t : Tag) : ℕ × ℕ :=
  match n%12,t with
  | 1,.aLast => (2,6)    | 1,.b _ => (72,73)
  | 1,.f1 => (4,0)       | 1,.f2 => (64,65)
  | 4,.aLast => (3,1)    | 4,.b _ => (73,72)
  | 4,.f1 => (17,16)     | 4,.f2 => (0,8)
  | 7,.aLast => (1,3)    | 7,.b _ => (72,64)
  | 7,.f1 => (67,66)
  | 10,.aLast => (0,1)   | 10,.b _ => (64,72)
  | 10,.f1 => (65,64)
  | _,_ => (0,0)

private def prefixPair (l h : ℕ) (p : ℕ × ℕ) := (tower l h p.1,tower l h p.2)

/-- Pivots and their adjacent new endpoints in chronological orientation. -/
def turnWords (n : ℕ) (t : Tag) : ℕ × ℕ :=
  match t with
  | .a8 => prefixPair 11 ((n-10)/3) (36,32)
  | .a5 => prefixPair 11 ((n-10)/3) (0,2)
  | .a b => prefixPair (b+3) ((n-2-b)/3) (aTail b)
  | .b9 => prefixPair 12 ((n-10)/3) (73,72)
  | .b b => if b=12 then central n t else
      prefixPair 12 ((b-12)/3) (bTail ((n-1-b)/3))
  | _ => central n t

def word (q : ℕ) : Port → ℤ
  | .start => V (13+3*q+1)
  | .stop => V (13+3*q+2)
  | .pivot t => (turnWords (13+3*q) t).1
  | .exit t => (turnWords (13+3*q) t).2

end FibRun.Hamilton.Schedule
