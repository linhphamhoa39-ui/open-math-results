import FibRun.Hamilton.SpatialForm
import FibRun.Hamilton.CutLabels
import FibRun.Hamilton.CutCenter

namespace FibRun.Hamilton.CutBlocks
open Schedule LowProfile

def ordinaryBefore (m : ℕ) := (ids (m-7) 5 1).tail.flatMap (group m)
def ordinaryAfter (m : ℕ) := (ids (m-7) 3 3).tail.reverse.flatMap (group m)

private theorem first_index {M : ℕ} (h : 5≤M) (s t : ℕ) (hs : s=5∧t=1 ∨ s=3∧t=3) :
    ids M s t=s::(ids M s t).tail := by
  by_cases h9 : 9≤M
  · have a := ids_shift (M-4) s t hs (by omega)
    rw [show M-4+4=M by omega] at a
    rw [a]; rfl
  · interval_cases M <;> rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem split_all (m : ℕ) (hm : 15≤m) :
    Z m=group m 5++ordinaryBefore m++core m++ordinaryAfter m++group m 3 := by
  rw [split_core m (by omega)]
  have ha : prefixRows m=group m 5++ordinaryBefore m := by
    unfold prefixRows
    conv_lhs => rw [first_index (M:=m-7) (by omega) 5 1 (by decide)]
    rfl
  have hb : suffixRows m=ordinaryAfter m++group m 3 := by
    unfold suffixRows
    conv_lhs => rw [first_index (M:=m-7) (by omega) 3 3 (by decide),List.reverse_cons,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,ordinaryAfter]
  simp only [ha,hb,List.append_assoc]

/-- Ordered cuts in the literal Gray list. The two ordinary B hypotheses
request their local row certificates on the opposite sides of the central
window. They do not include the distinguished B9, A, or central cuts. -/
theorem assemble_order (q : ℕ)
    (upper : ((ascPorts q).map (portPair q)).Sublist (originalEdges (ordinaryBefore (15+3*q))))
    (lower : ((descPorts q).map (portPair q)).Sublist (originalEdges (ordinaryAfter (15+3*q)))) :
    ((spatial q).map (portPair q)).Sublist (originalEdges (Z (15+3*q))) := by
  rw [spatial_form,split_all _ (by omega)]
  simp only [List.map_append,List.map_cons,List.map_nil]
  rw [aPorts_values,corePorts_values,b9_port]
  exact keeps_append (keeps_append (keeps_append (keeps_append (outerA_occurs q) upper)
    (central_occurs (by omega) (by omega))) lower) (b9_group q)

end FibRun.Hamilton.CutBlocks
