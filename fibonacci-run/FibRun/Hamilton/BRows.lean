import FibRun.Hamilton.GrayColumns
import FibRun.Hamilton.CutA

namespace FibRun.Hamilton.CutBlocks
open OneGray LowProfile

private theorem infix_left {α} (x y : List α) : x <:+: x++y := ⟨[],y,rfl⟩
private theorem infix_right {α} (x y : List α) : y <:+: x++y := ⟨x,[],by simp⟩

private theorem infix_flatMap {α β} (f : α → List β) {l : List α} {i : α} (hi : i∈l) : f i <:+: l.flatMap f := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hi
  exact ⟨u.flatMap f,v.flatMap f,by simp [List.append_assoc]⟩

private theorem one_upto {n : ℕ} (h : 1≤n) : 1∈upto n := by
  exact List.mem_map.mpr ⟨0,List.mem_range.mpr h,rfl⟩

/-- A generic interior odd pivot contains its shorter j=1 row in reverse and its
longer row, possibly after dropping the head, in forward order. -/
theorem interiorRows {m r : ℕ} (h₁ : 5≤r) (h₂ : r+3≤m) (ho : r%2=1) :
    (FibRun.Hamilton.slab (m-r+1) 1).reverse <:+: group m r ∧
      (FibRun.Hamilton.slab (m-r) 1).tail <:+: group m r := by
  let k := m-r
  let a := (r-3)/2
  let K := FibRun.Hamilton.slab (k+1)
  let L := FibRun.Hamilton.slab k
  have ha : 1≤a := by dsimp [a]; omega
  have hb : (r-1)/2=a+1 := by dsimp [a]; omega
  change (K 1).reverse <:+: group m r ∧ (L 1).tail <:+: group m r
  by_cases mode : r%4=1
  · let F := fun i : ℕ => if i%2=0 then K i else (K i).reverse
    let J := fun i : ℕ => if i%2=0 then L i else (L i).reverse
    have he : group m r=(upto a).flatMap F ++ ((upto (a+1)).flatMap J).reverse := by
      simp only [group,words,delta,Id.run,pure,Bind.bind,if_neg (show ¬r=3 by omega)]
      simp only [mode,show r≠m-1 by omega,ne_eq,not_false_eq_true,bne_iff_ne,decide_true, Bool.and_self, if_true]
      simp [literal_parts,Expr.literal,List.flatMap_map,Function.comp_def,literal_tiltSlab,F,J,K,L,k,a,hb,
        show (r != m-1) = true by simp [show r≠m-1 by omega]]
    rw [he]
    have kf : (K 1).reverse <:+: (upto a).flatMap F := infix_flatMap F (one_upto ha)
    have jl : (L 1).reverse <:+: (upto (a+1)).flatMap J := infix_flatMap J (one_upto (by omega))
    have tail : (L 1).tail <:+: L 1 := (List.tail_suffix _).isInfix
    exact ⟨kf.trans (infix_left _ _),tail.trans ((by simpa using jl.reverse : L 1 <:+: _).trans (infix_right _ _))⟩
  · let H := fun i : ℕ => (L i).take 1
    let P := fun i : ℕ => if i%2=0 then (L (i+1)).tail++K i else ((L (i+1)).tail++K i).reverse
    have he : group m r=(upto (a+1)).flatMap H ++ (upto a).reverse.flatMap P ++ (L 1).tail := by
      simp [group,words,delta,Id.run,show r≠3 by omega,mode,show r≠m-1 by omega,show r≠m-2 by omega,show r≠m by omega,
        literal_parts,List.flatMap_map,Function.comp_def,Expr.literal,literal_slab,literal_tilt,H,P,K,L,k,a]
      simp only [←List.map_reverse,List.flatMap_map,Function.comp_def,literal_tilt,Expr.literal,literal_slab,List.reverse_append]
    rw [he]
    refine ⟨?_,infix_right _ _⟩
    have hit : P 1 <:+: (upto a).reverse.flatMap P := infix_flatMap P (List.mem_reverse.mpr (one_upto ha))
    have inf : (K 1).reverse <:+: P 1 := by simpa [P] using infix_left (K 1).reverse ((L 2).tail.reverse)
    exact (inf.trans hit).trans ((infix_right _ _).trans (infix_left _ _))

private theorem tail_map' {α β : Type} (l : List α) (f : α→β) : (l.map f).tail=l.tail.map f := by cases l <;> rfl

theorem tail_lift (a : ℕ) {u v : ℤ} (he : (u,v)∈([(73,72),(72,64)] : List E)) :
    [(nested 12 a u,nested 12 a v)].Sublist (originalEdges (Z (12+3*a)).tail) := by
  apply keeps_infix _ (b_triple_tail a)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [List.singleton_sublist,originalEdges]

private theorem slab_one (k : ℕ) : FibRun.Hamilton.slab k 1 = (Z k).map (addWord k) := by simp [FibRun.Hamilton.slab,Q,addWord]

/-- An even-width first block reverses the suffix edge. An odd-width first block keeps it. -/
theorem in_group_B {m r a : ℕ} (hr : 5≤r) (hm : r+3≤m) (ho : r%2=1) {u v : ℤ}
    (base : (u,v)∈([(73,72),(72,64)] : List E)) :
    (m-r=12+3*a → [(nested 12 (a+1) u,nested 12 (a+1) v)].Sublist (originalEdges (group m r))) ∧
    (m-r+1=12+3*a → [(nested 12 (a+1) v,nested 12 (a+1) u)].Sublist (originalEdges (group m r))) := by
  obtain ⟨sh,lo⟩ := interiorRows hr hm ho
  have h := tail_lift a base
  have full := keeps_infix h (List.tail_suffix (Z (12+3*a))).isInfix
  constructor
  · intro k; apply keeps_infix _ lo
    rw [k,slab_one,tail_map',edges_map]
    exact h.map (addEdge (12+3*a))
  · intro k; apply keeps_infix _ sh
    rw [k,slab_one,edges_reverse,edges_map]
    exact ((full.map (addEdge (12+3*a))).reverse.map Prod.swap)

end FibRun.Hamilton.CutBlocks
