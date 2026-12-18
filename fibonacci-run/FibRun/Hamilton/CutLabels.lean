import FibRun.Hamilton.CutA
import FibRun.Hamilton.SpatialData
import FibRun.Hamilton.Labels

namespace FibRun.Hamilton.CutBlocks
open Schedule LowProfile

abbrev portPair (q : ℕ) := Prod.map (word q) (word q)

theorem nested_coe (w k u : ℕ) : nested w k (u:ℤ)=(tower w k u : ℤ) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tower,nested,addWord,ih]

theorem b9_port (q : ℕ) : portPair q (forwardPort .b9)=(nested 12 (q+1) 73,nested 12 (q+1) 72) := by
  change ((tower 12 ((13+3*q-10)/3) 73:ℤ),(tower 12 ((13+3*q-10)/3) 72:ℤ))=_
  rw [show (13+3*q-10)/3=q+1 by omega]
  exact Prod.ext (nested_coe 12 (q+1) 73).symm (nested_coe 12 (q+1) 72).symm

private theorem liftTower (w h u M : ℕ) (e : w+3*h=M) :
    (tower w (h+1) u:ℤ)=addWord M (tower w h u) := by
  simp [tower,addWord,e]

private theorem old_a (q : ℕ) (p : Port×Port) (hp : p∈aPorts q) :
    portPair (q+1) p=addEdge (14+3*q) (portPair q p) := by
  simp only [aPorts,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hp
  rcases hp with (rfl|rfl)|⟨j,hj,rfl⟩
  · change ((tower 11 _ 32:ℤ),(tower 11 _ 36:ℤ))=(addWord _ (tower 11 _ 32),addWord _ (tower 11 _ 36))
    rw [show (13+3*(q+1)-10)/3=(13+3*q-10)/3+1 by omega]
    rw [liftTower 11 ((13+3*q-10)/3) _ (14+3*q) (by omega),liftTower 11 ((13+3*q-10)/3) _ (14+3*q) (by omega)]
  · change ((tower 11 _ 2:ℤ),(tower 11 _ 0:ℤ))=(addWord _ (tower 11 _ 2),addWord _ (tower 11 _ 0))
    rw [show (13+3*(q+1)-10)/3=(13+3*q-10)/3+1 by omega]
    rw [liftTower 11 ((13+3*q-10)/3) _ (14+3*q) (by omega),liftTower 11 ((13+3*q-10)/3) _ (14+3*q) (by omega)]
  · let b := 11+3*j
    have hj' := List.mem_range.mp hj
    change ((tower (b+3) ((13+3*(q+1)-2-b)/3) (aTail b).2:ℤ),
      (tower (b+3) ((13+3*(q+1)-2-b)/3) (aTail b).1:ℤ))=
      (addWord (14+3*q) (tower (b+3) ((13+3*q-2-b)/3) (aTail b).2),
       addWord (14+3*q) (tower (b+3) ((13+3*q-2-b)/3) (aTail b).1))
    have eh : (13+3*(q+1)-2-b)/3=(13+3*q-2-b)/3+1 := by dsimp [b]; omega
    have ew : b+3+3*((13+3*q-2-b)/3)=14+3*q := by dsimp [b]; omega
    rw [eh,liftTower _ _ _ _ ew,liftTower _ _ _ _ ew]

private theorem new_a (q : ℕ) : portPair (q+1) (backwardPort (.a (11+3*q)))=
    addEdge (14+3*q) (aEdge (14+3*q)).swap := by
  let b := 11+3*q
  have w : b+3=14+3*q := by dsimp [b];omega
  have h : (13+3*(q+1)-2-b)/3=1 := by dsimp [b];omega
  change ((tower (b+3) ((13+3*(q+1)-2-b)/3) (aTail b).2:ℤ),
    (tower (b+3) ((13+3*(q+1)-2-b)/3) (aTail b).1:ℤ))=_
  rw [w,h]
  have h12 : b%12=(11+3*(q%4))%12 := by
    have e : b=(11+3*(q%4))+12*(q/4) := by dsimp [b]; omega
    rw [e]; simp
  have h4 : (14+3*q)%4=(14+3*(q%4))%4 := by omega
  have hl : q%4<4 := Nat.mod_lt _ (by decide)
  interval_cases k : q%4 <;> simp [aTail,aEdge,h12,h4,k,tower,addEdge,addWord]

private theorem outerA_succ (q : ℕ) : outerA (q+1)=(outerA q).map (addEdge (14+3*q))++
    [addEdge (14+3*q) (aEdge (14+3*q)).swap] := by
  simp only [outerA,innerA,flipped,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
    List.map_reverse,List.map_map,Function.comp_def,show 11+3*(q+1)=14+3*q by omega]
  rfl

theorem aPorts_values (q : ℕ) : (aPorts q).map (portPair q)=outerA q := by
  induction q with
  | zero => decide
  | succ q ih =>
    have e : aPorts (q+1)=aPorts q++[backwardPort (.a (11+3*q))] := by
      simp [aPorts,List.range_succ,List.append_assoc]
    rw [e,List.map_append,List.map_cons,List.map_nil,new_a,outerA_succ,←ih,List.map_map]
    congr 1
    apply List.map_congr_left; intro p hp; exact old_a q p hp

theorem corePorts_values (q : ℕ) : (corePorts q).map (portPair q)=centralEdges (15+3*q) := by
  have hn : (13+3*q)%12=1+3*(q%4) := by omega
  have hm : (15+3*q)%4=(3+3*(q%4))%4 := by omega
  have h4 : q%4<4 := Nat.mod_lt _ (by decide)
  interval_cases h' : q%4 <;>
    simp [corePorts,centralEdges,forwardPort,backwardPort,portPair,word,turnWords,central,hn,hm,h']

end FibRun.Hamilton.CutBlocks
