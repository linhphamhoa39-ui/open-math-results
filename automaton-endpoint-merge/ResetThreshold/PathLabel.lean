import ResetThreshold.PathAutomaton
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace ResetThreshold.Path

def phase (k d : ℤ) := if d%2=0 then -(d/2) else d/2-k+1

def nodePhase (k : ℤ) : Node → ℤ
  | .upper d | .lower d => phase k d
  | .joint => 0

def taper : Node → ℤ
  | .lower d => if d%2=0 then 2*d else -(2*d)
  | _ => 0

def label (k t u : ℤ) (i : Node) := u*spacing t*nodePhase k i + taper i

def bit (c : Bool) : ℤ := if c then 0 else 1

def offset (k t u : ℤ) (c : Bool) := u*spacing t*(k-1+bit c)+1-2*bit c

private def edgeCases (j k t x d : ℤ) : Prop :=
  ((x=0 ∨ x=rankCycle j k ∨ x= -rankCycle j k) ∧ -1≤d ∧ d≤1) ∨
  (x=delta k t ∧ d=1-spacing t) ∨ (x= -delta k t ∧ d=spacing t-1)

set_option maxHeartbeats 3000000 in
private theorem classify {j k t : ℤ} (hj : 2≤j) (hk : 2≤k) (ht : 2≤t)
    {i : Node} (hi : Valid j k t i) (c : Bool) :
    edgeCases j k t (nodePhase k i + nodePhase k (step j k t c i)+k-1+bit c)
      (taper i+taper (step j k t c i)+1-2*bit c) := by
  cases i <;> cases c <;>
    simp only [step,Valid,bit,Bool.false_eq_true,if_false,if_true] at * <;>
    (try split_ifs) <;> (try simp only [nodePhase,taper,phase,edgeCases,rankCycle,delta,spacing]) <;>
    (try split_ifs) <;> omega

theorem edge_error {j k t u v : ℤ} (hj : 2≤j) (hk : 2≤k) (ht : 2≤t)
    (hu : u*delta k t = 1+rankCycle j k*v)
    {i : Node} (hi : Valid j k t i) (c : Bool) :
    ∃ z e : ℤ, -1≤e ∧ e≤1 ∧
      label k t u (step j k t c i) = -label k t u i-offset k t u c + circumference j k t*z+e := by
  have h := classify hj hk ht hi c
  generalize hs : step j k t c i = i' at *
  let d := taper i+taper i'+1-2*bit c
  rcases h with ⟨hx,hl,hr⟩ | ⟨hx,hd⟩ | ⟨hx,hd⟩
  · rcases hx with hx | hx | hx
    · refine ⟨0,d,hl,hr,?_⟩; unfold label offset circumference d; linear_combination u*(spacing t)*hx
    · refine ⟨u,d,hl,hr,?_⟩; unfold label offset circumference d; linear_combination u*(spacing t)*hx
    · refine ⟨-u,d,hl,hr,?_⟩; unfold label offset circumference d; linear_combination u*(spacing t)*hx
  · refine ⟨v,1,by decide,by decide,?_⟩
    unfold label offset circumference
    linear_combination u*(spacing t)*hx + hd + (spacing t)*hu
  · refine ⟨-v,-1,by decide,by decide,?_⟩
    unfold label offset circumference
    linear_combination u*(spacing t)*hx + hd - (spacing t)*hu

end ResetThreshold.Path
