import ResetThreshold.PathProjection
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

namespace ResetThreshold.Gap
open Path

/-- Physical signed index: positive on the upper arm and negative on the lower arm. -/
def index : Node → ℤ
  | .upper d => d
  | .joint => 0
  | .lower d => -d

def node (x : ℤ) : Node := if x=0 then .joint else if 0<x then .upper x else .lower (-x)

def inside (j k t x : ℤ) := 1-t≤x ∧ x≤j+2*k

def act (j k t : ℤ) (c : Bool) (x : ℤ) :=
  if x=0 then (if c then -1 else 2*k)
  else if 0<x then
    if c then (if x%2=1 then x-1 else min (x+1) (j+2*k))
    else if x%2=1 then min (x+1) (j+2*k) else x-1
  else if c then
    if x= -1 then 2*k-1 else if x%2=0 then max (x-1) (1-t) else x+1
  else if x%2=0 then x+1 else max (x-1) (1-t)

def walk (j k t : ℤ) (w : List Bool) (x : ℤ) := w.foldl (fun q c => act j k t c q) x

def answer (j k t : ℤ) :=
  j+6*k-1 + (if j<4*(t-k) then 0 else if t=2*k then 1 else 2)

theorem index_inside {j k t : ℤ} (hj : 2≤j) (hk : 2≤k) (ht : 2≤t)
    {x : Node} (h : Valid j k t x) : inside j k t (index x) := by
  cases x <;> simp only [Valid,index,inside] at * <;> constructor <;> omega

theorem valid_node {j k t x : ℤ} (h : inside j k t x) : Valid j k t (node x) := by
  unfold inside at h; unfold node; split_ifs <;> simp only [Valid] <;> first | trivial | constructor <;> omega

@[simp] theorem index_node (x : ℤ) : index (node x)=x := by
  unfold node; split_ifs <;> simp_all [index]

theorem node_index {j k t : ℤ} {x : Node} (h : Valid j k t x) : node (index x)=x := by
  cases x <;> simp only [Valid,index,node] at * <;> (try split_ifs) <;> first | rfl | (simp_all <;> omega)

theorem index_act {j k t : ℤ} (_hj : 2≤j) (hk : 2≤k) (_ht : 2≤t)
    {x : Node} (hx : Valid j k t x) (c : Bool) : index (step j k t c x)=act j k t c (index x) := by
  cases x <;> cases c <;>
    simp only [Valid,step,act,index,Bool.false_eq_true,if_false,if_true] at * <;>
    (try split_ifs) <;> (try simp only [index]) <;> omega

theorem walk_index {j k t : ℤ} (hj : 2≤j) (hk : 2≤k) (ht : 2≤t)
    {x : Node} (h : Valid j k t x) (w : List Bool) :
    index (run j k t w x)=walk j k t w (index x) := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    change index (run j k t w (step j k t c x))=walk j k t w (act j k t c (index x))
    rw [ih (step_valid hj hk ht h c),index_act hj hk ht h]

theorem act_inside {j k t x : ℤ} (hj : 2≤j) (hk : 2≤k) (ht : 2≤t)
    (h : inside j k t x) (c : Bool) : inside j k t (act j k t c x) := by
  have hv := valid_node h
  simpa [index_act hj hk ht hv] using index_inside hj hk ht (step_valid hj hk ht hv c)

end ResetThreshold.Gap
