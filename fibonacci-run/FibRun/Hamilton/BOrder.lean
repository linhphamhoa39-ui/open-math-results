import FibRun.Hamilton.BRows
import FibRun.Hamilton.CutLabels
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Flatten

namespace FibRun.Hamilton.CutBlocks
open LowProfile Schedule

private def pivotB (t : ℕ) := 6+3*t+(if t%2=0 then 1 else 0)

private theorem ordinary_values {q t : ℕ} (ht : t<q) :
    portPair q (bPort q t) = if t%4=0 then (nested 12 (q-t) 72,nested 12 (q-t) 73)
      else if t%4=1 then (nested 12 (q-t) 73,nested 12 (q-t) 72)
      else if t%4=2 then (nested 12 (q-t) 64,nested 12 (q-t) 72)
      else (nested 12 (q-t) 72,nested 12 (q-t) 64) := by
  let b := 12+3*(q-t)
  have eb : b≠12 := by dsimp [b]; omega
  have eh : (b-12)/3=q-t := by dsimp [b]; omega
  have et : (13+3*q-1-b)/3=t := by dsimp [b]; omega
  have ep : turnWords (13+3*q) (.b b) =
      (tower 12 (q-t) (bTail t).1,tower 12 (q-t) (bTail t).2) := by
    rw [turnWords,if_neg eb,eh,et]; rfl
  have hl := Nat.mod_lt t (by decide : 0<4)
  interval_cases e : t%4 <;>
    simp [bPort,bTag,portPair,forwardPort,backwardPort,word,←show b=12+3*(q-t) from rfl,ep,bTail,e] <;> constructor <;> exact (nested_coe _ _ _).symm

private theorem ordinary_edge {q t : ℕ} (ht : t<q) :
    [portPair q (bPort q t)].Sublist (originalEdges (group (15+3*q) (pivotB t))) := by
  let a := q-t-1
  have e : q-t=a+1 := by dsimp [a]; omega
  have he : pivotB t%2=1 := by unfold pivotB; split <;> omega
  have hr : 5≤pivotB t := by unfold pivotB; omega
  have hm : pivotB t+3≤15+3*q := by unfold pivotB; split <;> omega
  have h := @in_group_B (15+3*q) (pivotB t) a hr hm he
  have hl := Nat.mod_lt t (by decide : 0<4)
  rw [ordinary_values ht,e]
  interval_cases h4 : t%4
  · simp only [if_true]
    apply (h (u:=73) (v:=72) (by decide)).2
    simp [pivotB,show t%2=0 by omega,a]; omega
  · simp only [reduceCtorEq,if_false,if_true]
    apply (h (u:=73) (v:=72) (by decide)).1
    simp [pivotB,show t%2≠0 by omega,a]; omega
  · simp only [reduceCtorEq,if_false,if_true]
    apply (h (u:=72) (v:=64) (by decide)).2
    simp [pivotB,show t%2=0 by omega,a]; omega
  · simp only [reduceCtorEq,if_false]
    apply (h (u:=72) (v:=64) (by decide)).1
    simp [pivotB,show t%2≠0 by omega,a]; omega

private theorem pivot_increasing : StrictMono pivotB := by
  intro x y e; unfold pivotB; split <;> split <;> omega

private theorem selected_rows (q s r : ℕ) (pred : ℕ → Bool)
    (hs : s=5 ∧ r=1 ∨ s=3 ∧ r=3)
    (hmod : ∀ t,pred t=true → (pivotB t)%4=r) :
    (((List.range q).filter pred).map pivotB).Sublist (ids (15+3*q-7) s r).tail := by
  have sorted := (List.sorted_lt_range q).sublist (List.filter_sublist (p:=pred))
  have mapped : (((List.range q).filter pred).map pivotB).Sorted (·<·) := by
    rw [List.Sorted,List.pairwise_map]; exact sorted.imp (fun h => pivot_increasing h)
  have target : (ids (15+3*q-7) s r).tail.Sorted (·<·) :=
    ((List.sorted_lt_range _).sublist (List.filter_sublist (p:=_))).sublist (List.tail_sublist _)
  refine List.sublist_of_subperm_of_sorted (List.subperm_of_subset mapped.nodup ?_) mapped target
  intro y hy
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
  obtain ⟨ht,hm⟩ := List.mem_filter.mp ht
  have hq := List.mem_range.mp ht
  have hr := hmod t hm
  rw [show 15+3*q-7=(15+3*q-11)+4 by omega,ids_shift _ _ _ hs (by omega),List.tail_cons]
  apply List.mem_map.mpr
  refine ⟨pivotB t-4,?_,by unfold pivotB; omega⟩
  simp only [ids,List.mem_filter,List.mem_range,decide_eq_true_eq]
  have hlo : 6≤pivotB t := by unfold pivotB; omega
  have hhi : pivotB t≤7+3*t := by unfold pivotB; split <;> omega
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

private theorem rows_edges {q : ℕ} (ts rs : List ℕ)
    (sub : (ts.map pivotB).Sublist rs) (bound : ∀ t∈ts,t<q) :
    (ts.map (fun t=>portPair q (bPort q t))).Sublist
    (originalEdges (rs.flatMap (group (15+3*q)))) := by
  let g := group (15+3*q)
  let edges := fun r=>originalEdges (g r)
  have localEdges : (ts.map (fun t=>portPair q (bPort q t))).Sublist ((ts.map pivotB).flatMap edges) := by
    clear sub rs
    induction ts with
    | nil => exact List.Sublist.refl _
    | cons t ts ih =>
      exact (ordinary_edge (bound t List.mem_cons_self)).append (ih (fun v hv=>bound v (List.mem_cons_of_mem _ hv)))
  have allEdges : (rs.flatMap edges).Sublist (originalEdges (rs.flatMap g)) := by
    clear sub bound localEdges ts
    induction rs with
    | nil => exact List.Sublist.refl _
    | cons r rs ih => exact keeps_append (List.Sublist.refl _) ih
  exact localEdges.trans ((sub.flatMap edges).trans allEdges)

theorem b_asc_occurs (q : ℕ) :
    ((ascPorts q).map (portPair q)).Sublist
      (originalEdges (((ids (15+3*q-7) 5 1).tail).flatMap (group (15+3*q)))) := by
  simp only [ascPorts,List.map_map,Function.comp_def]
  apply rows_edges
  · apply selected_rows _ _ _ _ (by decide)
    intro t ht; simp [ascTest] at ht
    unfold pivotB; split <;> omega
  · intro t ht; exact List.mem_range.mp (List.mem_filter.mp ht).1

theorem b_desc_occurs (q : ℕ) :
    ((descPorts q).map (portPair q)).Sublist
      (originalEdges (((ids (15+3*q-7) 3 3).tail).reverse.flatMap (group (15+3*q)))) := by
  simp only [descPorts,List.map_map,Function.comp_def]
  apply rows_edges
  · unfold descTimes; rw [List.map_reverse]; apply List.Sublist.reverse
    apply selected_rows _ _ _ _ (by decide)
    intro t ht; simp [ascTest] at ht
    unfold pivotB; split <;> omega
  · intro t ht; exact List.mem_range.mp (List.mem_filter.mp (List.mem_reverse.mp ht)).1

end FibRun.Hamilton.CutBlocks
