import OneGray.Order
import FibRun.Hamilton.Language

namespace FibRun.Hamilton
open OneGray

/-- Multiplicity is additive under concatenation, including every BKV reversal. -/
def weight (z : ℕ → List ℤ) (x : ℤ) (e : Expr) : ℤ := (e.literal z []).count x

lemma weight_parts {z : ℕ → List ℤ} {x : ℤ} (es : List Expr) :
    weight z x (parts es)=(es.map (weight z x)).sum := by
  suffices h : ∀ a, weight z x (es.foldl Expr.append a)=weight z x a+(es.map (weight z x)).sum by
    simpa [parts,weight,Expr.literal] using h Expr.empty
  induction es with
  | nil => simp
  | cons e es ih => intro a; rw [List.foldl_cons,ih]; simp [weight,Expr.literal,List.count_append]; ring

@[simp] private lemma weight_append {z : ℕ → List ℤ} {x : ℤ} (a b : Expr) :
    weight z x (.append a b)=weight z x a+weight z x b := by simp [weight,Expr.literal,List.count_append]

@[simp] private lemma weight_rev {z : ℕ → List ℤ} {x : ℤ} (a : Expr) :
    weight z x a.rev=weight z x a := by simp [weight,Expr.literal]

@[simp] private lemma weight_orient {z : ℕ → List ℤ} {x : ℤ} (a : Expr) (j : ℕ) :
    weight z x (orient a j)=weight z x a := by unfold orient; split <;> simp

private lemma first_tail {z : ℕ → List ℤ} {x : ℤ} (a : Expr) :
    weight z x a.first + weight z x a.tail=weight z x a := by
  unfold weight; simp only [Expr.literal]; cases h : a.literal z [] <;> simp [List.count_cons]; omega

/-- Sum over indexes one through n, exactly the increasing index list of the paper. -/
def uptoSum (n : ℕ) (f : ℕ → ℤ) := ((upto n).map f).sum

lemma sum_upto (n : ℕ) (f : ℕ → ℤ) : ((upto n).map f).sum=uptoSum n f := rfl

private theorem weight_parts_map {z : ℕ → List ℤ} {x : ℤ} (n : ℕ) (f : ℕ → Expr) :
    weight z x (parts ((upto n).map f))=uptoSum n (fun j => weight z x (f j)) := by
  simp [weight_parts,uptoSum,List.map_map,Function.comp_def]

@[simp] lemma uptoSum_zero (f : ℕ → ℤ) : uptoSum 0 f=0 := by rfl

lemma uptoSum_succ (n : ℕ) (f : ℕ → ℤ) : uptoSum (n+1) f=uptoSum n f+f (n+1) := by
  simp [uptoSum,upto,List.range_succ]

lemma uptoSum_first (n : ℕ) (f : ℕ → ℤ) : uptoSum (n+1) f=f 1+uptoSum n (fun j => f (j+1)) := by
  induction n with
  | zero => simp [uptoSum_succ]
  | succ n ih => rw [uptoSum_succ (n+1),ih,uptoSum_succ n]; ring

lemma uptoSum_add (n : ℕ) (f g : ℕ → ℤ) : uptoSum n (fun j => f j+g j)=uptoSum n f+uptoSum n g := by
  induction n with
  | zero => simp
  | succ n ih => rw [uptoSum_succ,uptoSum_succ,uptoSum_succ,ih]; ring

/-- Contribution of a full group of prefixes of width r. -/
def groupWeight (z : ℕ → List ℤ) (x : ℤ) (m r : ℕ) : ℤ :=
  uptoSum ((r-1)/2) (fun j => weight z x (prefixedZ r j (m-r)))

/-- The alternating seam splits every `L i` into its first and remaining words. -/
private theorem split_seam {z : ℕ → List ℤ} {x : ℤ} (a : ℕ) (K L : ℕ → Expr) :
    weight z x (parts (((upto (a+1)).map (fun i => (L i).first)) ++
      (upto a).reverse.map (fun i => orient (.append (L (i+1)).tail (K i)) i) ++ [(L 1).tail]))=
      uptoSum a (fun j => weight z x (K j)) + uptoSum (a+1) (fun j => weight z x (L j)) := by
  have reassemble (n : ℕ) : uptoSum n (fun j => weight z x (L j).first) +
      uptoSum n (fun j => weight z x (L j).tail) = uptoSum n (fun j => weight z x (L j)) := by
    rw [←uptoSum_add]; simp only [first_tail]
  rw [←reassemble (a+1)]
  rw [uptoSum_first a (fun j => weight z x (L j).tail)]
  simp only [weight_parts,List.map_append,List.map_map,List.map_reverse,List.sum_append,List.sum_reverse,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Function.comp_def,weight_orient,weight_append]
  change uptoSum (a+1) _+uptoSum a (fun j => weight z x (L (j+1)).tail+weight z x (K j))+_= _
  rw [uptoSum_add]; ring

@[simp] private lemma tilt {z : ℕ → List ℤ} {x : ℤ} (w j k i : ℕ) (e : Expr) :
    weight z x (OneGray.block w j k (orient e i))=weight z x (OneGray.block w j k e) := by
  unfold orient; split <;> simp [OneGray.block,weight,Expr.literal,List.map_reverse]

private lemma groups_two {z : ℕ → List ℤ} {x : ℤ} (m r : ℕ) (hr : 3≤r) (hm : r≤m) (ho : r%2=1) :
    groupWeight z x m (r-1)+groupWeight z x m r=
    uptoSum ((r-3)/2) (fun j => weight z x (prefixedZ (r-1) j (m-r+1))) +
    uptoSum ((r-1)/2) (fun j => weight z x (prefixedZ r j (m-r))) := by
  unfold groupWeight
  rw [show (r-1-1)/2=(r-3)/2 by omega,show m-(r-1)=m-r+1 by omega]

private theorem last_three {z : ℕ → List ℤ} {x : ℤ} (m r : ℕ) (hm : 4≤m) (hr : r=m-1) (ho : r%2=1) :
    let a := (m-4)/2
    let K := fun j => prefixedZ (m-2) j 2
    let L := fun j => prefixedZ (m-1) j 1
    let M := fun j => prefixedZ m j 0
    let pairs := fun j => orient (.append (M (j+1)) (L j)) (if r%4=1 then j-1 else j)
    let path := parts (((upto a).map K) ++ [L ((m-2)/2),(parts ((upto a).map pairs)).rev])
    weight z x (if r%4=1 then .append path (M 1) else path) =
      groupWeight z x m (r-1)+groupWeight z x m r+groupWeight z x m m-
        (if m%4=0 then weight z x (M 1) else 0) := by
  dsimp only
  let a := (m-4)/2
  let K := fun j => prefixedZ (m-2) j 2
  let L := fun j => prefixedZ (m-1) j 1
  let M := fun j => prefixedZ m j 0
  have gK : groupWeight z x m (r-1)=uptoSum a (fun j => weight z x (K j)) := by
    unfold groupWeight; rw [show (r-1-1)/2=a by dsimp [a]; omega,show m-(r-1)=2 by omega]
    rw [show r-1=m-2 by omega]
  have gL : groupWeight z x m r=uptoSum a (fun j => weight z x (L j))+weight z x (L (a+1)) := by
    unfold groupWeight; rw [show (r-1)/2=a+1 by dsimp [a]; omega,show m-r=1 by omega,hr,uptoSum_succ]
  have gM : groupWeight z x m m=weight z x (M 1)+uptoSum a (fun j => weight z x (M (j+1))) := by
    unfold groupWeight; rw [show (m-1)/2=a+1 by dsimp [a]; omega,Nat.sub_self,uptoSum_first]
  rw [gK,gL,gM,show (m-2)/2=a+1 by dsimp [a]; omega]
  have hp : (r%4=1) ↔ ¬m%4=0 := by omega
  by_cases he : r%4=1 <;> simp only [he,if_true,if_false,weight_append,weight_parts,List.map_append,List.map_map,
    List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,weight_rev,Function.comp_def,weight_orient]
  all_goals
    simp only [sum_upto,uptoSum_add]
    dsimp only [K,L,M,a]
    split_ifs <;> omega

/-- Normalization of a single odd pivot, including the extra width at an even right boundary. -/
theorem delta_weight {z : ℕ → List ℤ} {x : ℤ} (m r : ℕ) (hm : 4≤m) (hr : 3≤r) (hle : r≤m) (ho : r%2=1) :
    weight z x (delta m r)=groupWeight z x m (r-1)+groupWeight z x m r+
      (if r=m-1 then groupWeight z x m m-(if m%4=0 then weight z x (prefixedZ m 1 0) else 0) else 0) := by
  simp only [delta,Id.run,pure,Bind.bind]
  split
  · rename_i he; subst r
    by_cases hm4 : m=4
    · subst m; simp [groupWeight,uptoSum,upto,List.range_succ]
    · rw [if_neg (by omega)]; simp [groupWeight,uptoSum,upto,List.range_succ]
  split
  · rename_i he
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at he
    rw [if_neg he.2,add_zero,groups_two m r hr hle ho]
    simp only [weight_append,weight_rev,weight_parts_map,tilt,prefixedZ]
  split
  · rename_i he
    have h := last_three (z:=z) (x:=x) m r hm he ho
    dsimp only at h
    rw [h]; ring
  split
  · rename_i he
    rw [add_zero,groups_two m r hr hle ho]
    rw [show m-r=2 by omega,show (r-3)/2=(m-5)/2 by omega,show (r-1)/2=(m-3)/2 by omega]
    simp only [weight_append,weight_rev,weight_parts_map,tilt,prefixedZ]
  split
  · rename_i he; subst r
    rw [add_zero,groups_two m m hr (by omega) ho,Nat.sub_self]
    simp only [weight_append,weight_rev,weight_parts_map]
  · rw [add_zero,groups_two m r hr hle ho]
    have eqn : (r-1)/2=(r-3)/2+1 := by omega
    rw [eqn,split_seam]

end FibRun.Hamilton
