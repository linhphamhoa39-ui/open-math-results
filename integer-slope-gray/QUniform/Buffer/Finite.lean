import QUniform.Buffer.Codes
import QUniform.Splice

namespace QUniform.Buffer
open Splice

def signs : List ℤ := [-1,0,1]

def lift (d h x : ℕ) : Word := bits d x ++ List.replicate h false

theorem lift_parent (h x : ℕ) : lift 5 h (2*x)=lift 4 (h+1) x := by
  simp [lift,bits,List.replicate_succ,List.append_assoc]

def baseSign (k : ℕ) : ℤ := balance (((K k)++baseX k).map (bits 4))
def initialSign (r : Rule) : ℤ := baseSign r.left - (r.right.map baseSign).getD 0

def initialDomain (r : Rule) : List Word :=
  (X r).map (bits 5) ++ ((baseX r.left).map (fun x=>false::bits 4 x)) ++
  r.right.toList.flatMap (fun k=>(baseX k).map (fun x=>true::bits 4 x))

def initialOK (r : Rule) : Bool :=
  let e := ports r.parent (initialSign r)
  let v := (initialCode r.parent r.right).map (bits 5)
  decide (v.Perm (initialDomain r)) &&
    decide ((lift 4 1 e.1 :: (v ++ [lift 4 1 e.2])).Chain' Edge)

def connect (a b x y : Word) : Bool :=
  decide ((a=x ∧ b=y) ∨ (a=y ∧ b=x))

def touch (bit : Bool) (t : ℕ) (h : ℤ) (u v : ℕ) : Bool :=
  let e := ports t h
  connect (bits 5 u) (bits 5 v) (bit::bits 4 e.1) (bit::bits 4 e.2)

def ink (r : Rule) (i j : ℤ) : Option Bool → ℕ → ℕ → Bool
  | none,u,v => oneBit (bits 5 u) (bits 5 v)
  | some false,u,v => touch false r.left i u v
  | some true,u,v => r.right.any (fun t=>touch true t j u v)

def route (r : Rule) (i j : ℤ) : List (Link ℕ) :=
  (stepCode r.parent r.right i j).map fun c =>
    (if c<32 then none else some (decide (64≤c)),c%32)

def components (r : Rule) : List (Sum ℕ Bool) :=
  (X r).map Sum.inl ++ [.inr false] ++ r.right.toList.map (fun _ => .inr true)

def stepOK (r : Rule) (i j : ℤ) : Bool :=
  let e := ports r.parent (i-j)
  valid (ink r i j) (2*e.1) (2*e.2) (route r i j) &&
    decide ((tokens (route r i j)).Perm (components r))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem initialTable : rules.all initialOK = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem recursiveTable :
    rules.all (fun r => signs.all (fun i => signs.all (fun j =>
      if i-j∈signs ∧ (r.right=none → j=0) then stepOK r i j else true))) = true := by decide

theorem initial_checked {r : Rule} (hr : r∈rules) : initialOK r = true :=
  List.all_eq_true.mp initialTable r hr

theorem step_checked {r : Rule} (hr : r∈rules) {i j : ℤ} (hi : i∈signs) (hj : j∈signs)
    (hp : i-j∈signs) (hz : r.right=none → j=0) : stepOK r i j = true := by
  have a := List.all_eq_true.mp recursiveTable r hr
  have b := List.all_eq_true.mp a i hi
  have c := List.all_eq_true.mp b j hj
  rw [if_pos ⟨hp,hz⟩] at c
  exact c

end QUniform.Buffer
