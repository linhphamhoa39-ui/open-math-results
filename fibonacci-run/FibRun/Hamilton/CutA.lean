import FibRun.Hamilton.CutBlocks
import FibRun.Hamilton.LowCuts

namespace FibRun.Hamilton.CutBlocks

open LowProfile

def addWord (w : ℕ) (x : ℤ) := (2:ℤ)^w+x

def addEdge (w : ℕ) : E → E := Prod.map (addWord w) (addWord w)

def innerA : ℕ → List E
  | 0 => [(0,2),(36,32)]
  | q+1 => aEdge (14+3*q)::(innerA q).map (addEdge (11+3*q))

theorem edgeList_join_star (s : Summary) : edgeList (join s star)=edgeList s := by
  cases s with
  | none => rfl
  | some t => cases t with | mk a b c d => cases b <;> simp [edgeList,join,LowProfile.star,LowProfile.singleton,pair]

theorem edgeList_star_join (s : Summary) : edgeList (join star s)=edgeList s := by
  cases s <;> rfl

theorem lifted_profile (w : ℕ) (hw : 7≤w) : profile ((Z w).map (addWord w))=star := by
  have h := slab_all_high Z regular_Z w 1 (high_of_width hw (by decide))
  simpa [slab,dataRow,Slice.view,addWord] using h

theorem innerA_occurs (q : ℕ) : (innerA q).Sublist (originalEdges (Z (11+3*q))) := by
  induction q with
  | zero =>
    change [(0,2),(36,32)].Sublist (originalEdges (Z 11))
    exact (show [(0,2),(36,32)].Sublist (edgeList (bounded 11)) by decide).trans
      ((bounded_correct 11 (by decide)) ▸ kept_edges (Z 11))
  | succ q ih =>
    let w := 11+3*q
    obtain ⟨xs,hx⟩ := finish_group (m:=14+3*q) (by omega)
    have ht : 14+3*q-3=w := by dsimp [w]; omega
    rw [ht] at hx
    have low := ordinary_a_low (m:=14+3*q) (by omega) (by omega)
    rw [hx] at low
    change aEdge (14+3*q)∈edgeList (trace cutoff (xs++(Z w).map (addWord w))) at low
    rw [trace_append] at low
    change _ ∈ edgeList (join (profile xs) (profile ((Z w).map (addWord w)))) at low
    rw [lifted_profile w (by dsimp [w];omega),edgeList_join_star] at low
    have lh : [aEdge (14+3*q)].Sublist (originalEdges xs) :=
      List.singleton_sublist.mpr ((kept_edges xs).mem low)
    have rh : ((innerA q).map (addEdge w)).Sublist (originalEdges ((Z w).map (addWord w))) := by
      rw [edges_map]
      exact ih.map _
    rw [show 11+3*(q+1)=14+3*q by omega,hx]
    exact keeps_append lh rh

/-- Prefixing k copies of 001 to a suffix word of width w. Its leading zeros
are implicit in the literal integer encoding. -/
def nested (w : ℕ) : ℕ → ℤ → ℤ
  | 0,x => x
  | k+1,x => addWord (w+3*k) (nested w k x)

theorem nested_occurs {w : ℕ} (hw : 9≤w) (k : ℕ) :
    ∃ xs, Z (w+3*k)=xs++(Z w).map (nested w k) := by
  induction k with
  | zero => exact ⟨[],by simp [nested]⟩
  | succ k ih =>
    obtain ⟨xs,hx⟩ := finish_group (m:=w+3*(k+1)) (by omega)
    obtain ⟨ys,hy⟩ := ih
    rw [show w+3*(k+1)-3=w+3*k by omega,hy,List.map_append,List.map_map] at hx
    rw [←List.append_assoc] at hx
    exact ⟨_,hx⟩

theorem b9_occurs (k : ℕ) :
    [((nested 12 k 73),(nested 12 k 72))].Sublist (originalEdges (Z (12+3*k))) := by
  obtain ⟨xs,hx⟩ := nested_occurs (w:=12) (by decide) k
  rw [hx]
  have h : [(73,72)].Sublist (originalEdges (Z 12)) :=
    (show [(73,72)].Sublist (edgeList (bounded 12)) by decide).trans
      ((bounded_correct 12 (by decide)) ▸ kept_edges (Z 12))
  have hm := h.map (Prod.map (nested 12 k) (nested 12 k))
  rw [←edges_map] at hm
  simpa using keeps_append (List.nil_sublist (originalEdges xs)) hm

theorem group_five {m : ℕ} (hm : 12≤m) :
    ∃ trail, group m 5=((Z (m-4)).reverse.map (addWord (m-4)))++trail := by
  have h : 5≠m-1 := by omega
  have e : m-5+1=m-4 := by omega
  unfold group words
  simp only [OneGray.delta,Id.run,pure,bind,show ¬5=3 by decide,
    show 5%4=1 by decide,if_false,decide_true,Bool.true_and,bne_iff_ne,h,not_false_eq_true,if_true]
  rw [if_pos h]
  change ∃ _, (OneGray.Expr.literal Z [] _ ++ _)=_
  have left : words (OneGray.parts ((OneGray.upto ((5-3)/2)).map (fun j =>
        OneGray.block (5-1) j (m-5+1) (OneGray.orient (.previousZ (m-5+1)) j)))) =
      (Z (m-4)).reverse.map (addWord (m-4)) := by
    rw [e]
    rw [show OneGray.upto ((5-3)/2)=[1] by decide]
    simp [OneGray.orient,OneGray.parts,OneGray.block,words,OneGray.Expr.literal,addWord]
  change ∃ _, words _ ++ _=_
  rw [left]
  exact ⟨_,rfl⟩

def outerA (q : ℕ) := (flipped (innerA q)).map (addEdge (11+3*q))

theorem outerA_occurs (q : ℕ) :
    (outerA q).Sublist (originalEdges (group (15+3*q) 5)) := by
  obtain ⟨trail,h⟩ := group_five (m:=15+3*q) (by omega)
  rw [show 15+3*q-4=11+3*q by omega] at h
  rw [h]
  have hr := (innerA_occurs q).reverse.map Prod.swap
  change (flipped (innerA q)).Sublist (flipped (originalEdges (Z (11+3*q)))) at hr
  rw [←edges_reverse] at hr
  have hp := hr.map (addEdge (11+3*q))
  change (outerA q).Sublist ((originalEdges (Z (11+3*q)).reverse).map (Prod.map _ _)) at hp
  rw [←edges_map] at hp
  simpa using keeps_append hp (List.nil_sublist (originalEdges trail))

theorem b9_group (q : ℕ) :
    [((nested 12 (q+1) 73),(nested 12 (q+1) 72))].Sublist
      (originalEdges (group (15+3*q) 3)) := by
  have h := b9_occurs q
  have hr := h.map (addEdge (12+3*q))
  change List.Sublist _ ((originalEdges (Z (12+3*q))).map (Prod.map _ _)) at hr
  rw [←edges_map] at hr
  have eq : group (15+3*q) 3=(Z (12+3*q)).map (addWord (12+3*q)) := by
    simp [group,words,OneGray.delta,Id.run,OneGray.prefixedZ,OneGray.block,OneGray.Expr.literal,
      show 15+3*q-3=12+3*q by omega,addWord]
  rw [eq]
  exact hr

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
/-- The three consecutive low B labels survive even when the first word of
the lifted suffix list was separated off by an odd ordinary group. -/
theorem b_triple_tail (k : ℕ) :
    [nested 12 k 73,nested 12 k 72,nested 12 k 64] <:+: (Z (12+3*k)).tail := by
  obtain ⟨xs,hx⟩ := nested_occurs (w:=12) (by decide) k
  have hz : [73,72,64] <:+: (Z 12).tail := by decide
  have hm := hz.map (nested 12 k)
  rw [hx]
  apply hm.trans
  obtain ⟨a,as,e⟩ := List.exists_cons_of_ne_nil (Z_ne_nil 12)
  rw [e]
  cases xs with
  | nil => exact ⟨[],[],by simp⟩
  | cons y ys => exact ⟨ys++[nested 12 k a],[],by simp⟩

end FibRun.Hamilton.CutBlocks
