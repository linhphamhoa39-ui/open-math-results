import FibRun.Hamilton.Labels
import FibRun.Hamilton.Bits

namespace FibRun.Hamilton.Schedule
open Splice

def ports (t : Tag) : Port × Port := (.pivot t,.exit t)

def prefixA (q : ℕ) : List Tag := [.a8,.a5] ++ (List.range q).map (fun i => .a (11+3*i))
def suffixA (q : ℕ) : List Tag := if q%4<2 then [.aLast,.f1,.f2] else [.aLast,.f1]
def suffixB (q : ℕ) : List Tag := ((List.range (q+1)).map (fun i => .b (12+3*i))).reverse

theorem chronology (q : ℕ) :
    (diagram q).aPrefix.cuts=(prefixA q).map ports ∧
    (diagram q).aSuffix.cuts=(suffixA q).map ports ∧
    (diagram q).bSuffix.cuts=(suffixB q).map ports := by
  induction q using diagram.induct with
  | case1 | case2 | case3 | case4 => decide
  | case5 q ih =>
    obtain ⟨ha,hf,hb⟩ := ih
    simp only [diagram,grow,extend,Strip.cuts,Turn.pos,turn,ha,hf,hb]
    have hqa : 13+3*q-2=11+3*q := by omega
    have hqb : q+4+1=(q+1)+4 := by omega
    simp only [prefixA,suffixA,suffixB,Nat.add_mod_right,@List.range_add q 4,
      hqb,@List.range_add (q+1) 4,List.map_append,List.map_map,List.reverse_append,hqa]
    simp [ports,List.range_succ,List.map_map,List.append_assoc,Nat.add_mul,Nat.mul_add,add_assoc,
      Nat.add_comm,Nat.add_left_comm] <;> omega

/-- An ordinary high bit can be removed while every higher one-bit and the
short suffix are retained. -/
private theorem split_tower (L h u : ℕ) :
    tower L (h+1) u = 2^L + tower (L+3) h u := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [tower,ih]; conv_rhs => rw [tower]
    have ex : L+3*(h+1)=L+3+3*h := by omega
    rw [ex]; omega

private def high : ℕ → ℕ
  | 0 => 0
  | h+1 => 2^(3*h)+high h

theorem tower_value (L h u : ℕ) : tower L h u = high h*2^L+u := by
  induction h with
  | zero => simp [high,tower]
  | succ h ih => rw [tower,high,ih,pow_add]; ring

theorem tower_edge (L h u v : ℕ) (hu : u<2^L) (hv : v<2^L) (adj : BitEdge u v) :
    BitEdge (tower L h u) (tower L h v) := by
  simpa [tower_value] using bitEdge_prefix (high h) L (x:=u) (y:=v)
    (by positivity) (by exact_mod_cast hu) (by positivity) (by exact_mod_cast hv) adj

theorem erase_low (L h u : ℕ) (hu : u<2^L) :
    BitEdge (tower L (h+1) u) (tower (L+3) h u) := by
  rw [split_tower,tower_value]
  apply bitEdge_symm
  have hp (t : ℕ) : (2:ℤ)^(t+3)=2^(t+1)*4 := by rw [show t+3=(t+1)+2 by omega,pow_add]; norm_num
  have h := bitEdge_toggle (4*high h) L (x:=u) (by positivity) (by exact_mod_cast hu)
  push_cast at h ⊢
  rw [hp]
  convert h using 1 <;> ring

end FibRun.Hamilton.Schedule
