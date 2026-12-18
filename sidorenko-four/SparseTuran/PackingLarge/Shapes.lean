import SparseTuran.PackingLarge.Labels

namespace SparseTuran.PackingLarge

def triangleEdges : List (BitVec 6) := [15,51,60]
def coreEdges : List (BitVec 9) := [29,480,99,387,30]

def transversal (edges : List (BitVec w)) (t : BitVec w) : Bool :=
  edges.all (fun e => decide (e &&& t ≠ 0))

/-- Membership in either choice list implies the claimed size and the actual
transversal property of the residual component. -/
theorem triTrans_sound (t : BitVec 6) (ht : t ∈ triTrans) :
    wt t 6 = 2 ∧ transversal triangleEdges t = true := by
  have all : triTrans.all (fun x => decide (wt x 6 = 2) && transversal triangleEdges x) = true := by decide
  simpa using List.all_eq_true.mp all t ht

theorem coreTrans_sound (t : BitVec 9) (ht : t ∈ coreTrans) :
    wt t 9 = 3 ∧ transversal coreEdges t = true := by
  have all : coreTrans.all (fun x => decide (wt x 9 = 3) && transversal coreEdges x) = true := by decide
  simpa using List.all_eq_true.mp all t ht

end SparseTuran.PackingLarge
