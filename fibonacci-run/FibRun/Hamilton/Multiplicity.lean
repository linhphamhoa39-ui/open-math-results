import FibRun.Hamilton.GroupTotals
import FibRun.Hamilton.Basic

namespace FibRun.Hamilton
open OneGray

private lemma word_count (x : ℤ) (v : ℕ) : weight Z x (.word v)=(if x=v then 1 else 0) := by
  by_cases h : x=v <;> simp [weight,Expr.literal,h,eq_comm]

private lemma one_word (x : ℤ) (m : ℕ) : weight Z x (prefixedZ m 1 0)=weight Z x (.word 1) := by
  simp [weight,prefixedZ,OneGray.block,Expr.literal]

private lemma merged_filters (m : ℕ) (D : ℕ → ℤ) :
    (((List.range (m+1)).filter (fun r => decide (5≤r) && decide (r%4=1))).map D).sum+
    (((List.range (m+1)).filter (fun r => decide (3≤r) && decide (r%4=3))).map D).sum=
    uptoSum m (fun r => if 3≤r ∧ r%2=1 then D r else 0) := by
  rw [filteredSum,filteredSum,rangeSum_eq,rangeSum_eq]
  simp only [show ¬5≤0 by decide,show ¬3≤0 by decide,decide_false,Bool.false_and,Bool.false_eq_true,if_false,zero_add]
  rw [←uptoSum_add]; apply uptoSum_congr
  intro j hl hu
  simp only [Bool.and_eq_true,decide_eq_true_eq]; split_ifs <;> omega

/-- The multiplicity of each integer in the literal stage equals the full collection of
leading-factor fibers plus the all-zero word. -/
theorem Z_weight {m : ℕ} (hm : 4≤m) (x : ℤ) :
    ((Z m).count x : ℤ) = (if x=0 then 1 else 0)+uptoSum m (groupWeight Z x m) := by
  rw [Z_eq (by omega)]; change weight Z x (zeroRule m)=_
  have fz : groupWeight Z x m 0=0 := by simp [groupWeight]
  have fo : groupWeight Z x m 1=0 := by simp [groupWeight]
  let f := groupWeight Z x m
  let D := fun r => weight Z x (delta m r)
  let one := weight Z x (.word 1)
  let bonus := if m%4=0 then one else 0
  have deltaSum : uptoSum m (fun r => if 3≤r ∧ r%2=1 then D r else 0)+bonus=uptoSum m f := by
    rw [←combine_rows hm f one fz fo]; congr 1
    apply uptoSum_congr; intro r _ hr
    split <;> rename_i h
    · have he := delta_weight (z:=Z) (x:=x) m r hm h.1 hr h.2
      rw [one_word] at he; simpa [h,D,f,one] using he
    · simp [h]
  let l := List.range (m+1)
  let asc := l.filter fun r => decide (5≤r) && decide (r%4=1)
  let desc := l.filter fun r => decide (3≤r) && decide (r%4=3)
  have mf := merged_filters m D
  change (asc.map D).sum+(desc.map D).sum=_ at mf
  have center : (((if m%4=0 then [Expr.word 1,Expr.word 0] else [Expr.word 0])).map (weight Z x)).sum=
      (if x=0 then 1 else 0)+bonus := by
    dsimp [bonus,one]; split_ifs <;> simp [word_count, *]
  simp only [zeroRule,Id.run,pure,Bind.bind,if_neg (show ¬m≤2 by omega),if_neg (show ¬m=3 by omega),weight_parts,
    List.map_append,List.sum_append,List.map_map,List.map_reverse,List.sum_reverse,Function.comp_def]
  change (asc.map D).sum+_+(desc.map D).sum=_
  rw [center]; dsimp only [f] at deltaSum; omega

/-- A translated list contributes the multiplicity of the translated-back word. -/
theorem prefixed_weight (m r j : ℕ) (x : ℤ) :
    weight Z x (prefixedZ r j (m-r))=((Z (m-r)).count (x-offset m r j) : ℤ) := by
  unfold weight prefixedZ OneGray.block offset
  simp only [Expr.literal]
  generalize ((2^j-1)*2^(m-r) : ℕ)=d
  have h := List.count_map_of_injective (Z (m-r)) (fun y : ℤ => (d:ℤ)+y) (fun _ _ he => add_left_cancel he) (x-(d:ℤ))
  simpa [show (d:ℤ)+(x-d)=x by omega] using congrArg (fun n : ℕ => (n : ℤ)) h

end FibRun.Hamilton
