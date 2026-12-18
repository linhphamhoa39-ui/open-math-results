import FibRun.Hamilton.SpatialData

namespace FibRun.Hamilton.Schedule
open Splice

private theorem aPorts_add (q : ℕ) :
    aPorts (q+4)=aPorts q++[backwardPort (.a (11+3*q)),backwardPort (.a (14+3*q)),
      backwardPort (.a (17+3*q)),backwardPort (.a (20+3*q))] := by
  simp only [aPorts,@List.range_add q 4,List.map_append,List.map_map]
  change _ ++ (_ ++ [_,_,_,_]) = _
  simp only [List.append_assoc]
  simp only [Function.comp_apply,Nat.add_zero,show 11+3*(q+1)=14+3*q by omega,
    show 11+3*(q+2)=17+3*q by omega,show 11+3*(q+3)=20+3*q by omega]

private theorem times_add (q : ℕ) :
    ascTimes (q+4)=[1,2]++(ascTimes q).map (4+·) ∧
    descTimes (q+4)=(descTimes q).map (4+·)++[3,0] := by
  have e : ∀ t,ascTest (4+t)=ascTest t := by
    intro t; unfold ascTest; rw [show (4+t)%4=t%4 by omega]
  have e' : ascTest ∘ (4+·)=ascTest := funext e
  have e'' : (fun t=> !ascTest t) ∘ (4+·) = fun t=> !ascTest t :=
    funext (fun t=>congrArg Bool.not (e t))
  rw [show q+4=4+q by omega]
  simp only [ascTimes,descTimes,@List.range_add 4 q,List.filter_append,List.filter_map,e',e'',
    List.reverse_append,List.map_reverse]
  rw [show (List.range 4).filter ascTest=[1,2] by decide,show ((List.range 4).filter (fun t=> !ascTest t)).reverse=[3,0] by decide]
  exact ⟨rfl,rfl⟩

private theorem port_add (q t : ℕ) : bPort (q+4) (4+t)=bPort q t := by
  simp only [bPort,bTag,show (4+t)%4=t%4 by omega,show q+4-(4+t)=q-t by omega]

private theorem spatial_parts : ∀ q, (diagram q).front.cuts=aPorts q ∧
    (diagram q).middle.cuts=ascPorts q++corePorts q++descPorts q ∧
    (diagram q).bPivot=.pivot .b9 ∧ (diagram q).bExit=.exit .b9
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | q+4 => by
    obtain ⟨hA,hM,hp,he⟩ := spatial_parts q
    have a := (times_add q).1
    have b := (times_add q).2
    simp only [diagram,grow,extend,Strip.cuts,Turn.pos,Turn.neg,turn,hA,hM,hp,he,aPorts_add,
      ascPorts,descPorts,a,b,List.map_append,List.map_cons,List.map_nil,List.map_map,
      Function.comp_def,port_add,corePorts,show (q+4)%4=q%4 by omega,
      List.append_assoc,true_and,and_true]
    simp [bPort,bTag,forwardPort,backwardPort,List.append_assoc,
      show 13+3*q-2=11+3*q by omega,show 13+3*q+1=14+3*q by omega,
      show 13+3*q+4=17+3*q by omega,show 13+3*q+7=20+3*q by omega]
    refine ⟨by omega,by omega,?_⟩
    rw [show 13+3*q+2=12+3*(q+1) by omega,show 13+3*q+11=12+3*(q+4) by omega]
    rfl

theorem spatial_form (q : ℕ) :
    spatial q=aPorts q++ascPorts q++corePorts q++descPorts q++[forwardPort .b9] := by
  obtain ⟨a,b,c,d⟩ := spatial_parts q
  simp [spatial,a,b,c,d,forwardPort,List.append_assoc]

end FibRun.Hamilton.Schedule
