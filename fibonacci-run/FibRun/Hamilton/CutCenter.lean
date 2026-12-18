import FibRun.Hamilton.CutA

namespace FibRun.Hamilton.CutBlocks
open LowProfile

def nearIds (m s t : ℕ) := ((List.range 7).map (m-7+1+·)).filter (fun r=>decide (s≤r ∧ r%4=t))

theorem split_ids (m s t : ℕ) (hm : 7≤m) :
    ids m s t=ids (m-7) s t++nearIds m s t := by
  unfold ids nearIds
  rw [show m+1=m-7+1+7 by omega,@List.range_add (m-7+1) 7,List.filter_append]

def prefixRows (m : ℕ) := (ids (m-7) 5 1).flatMap (group m)

def core (m : ℕ) :=
  (nearIds m 5 1).flatMap (group m) ++ centerWords m ++ (nearIds m 3 3).reverse.flatMap (group m)

def suffixRows (m : ℕ) := (ids (m-7) 3 3).reverse.flatMap (group m)

theorem split_core (m : ℕ) (hm : 7≤m) : Z m=prefixRows m++core m++suffixRows m := by
  rw [grouped m (by omega),split_ids m 5 1 hm,split_ids m 3 3 hm]
  simp only [prefixRows,core,suffixRows,List.reverse_append,List.flatMap_append,List.append_assoc]

private theorem row_trace (m : ℕ) (rs : List ℕ) :
    profile (rs.flatMap (group m))=cat (rs.map (summaryDelta Z m)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change trace cutoff (group m r++rs.flatMap (group m))=join (summaryDelta Z m r) _
    rw [trace_append]
    change join (ep Z (OneGray.delta m r)) (profile (rs.flatMap (group m)))=_
    rw [ep_delta,ih]
    rfl

private theorem invisible {m : ℕ} {rs : List ℕ} (hne : rs≠[]) (hr : ∀ r∈rs,3≤r ∧ r%2=1 ∧ 7≤m-r) :
    profile (rs.flatMap (group m))=star := by
  rw [row_trace]
  have h : rs.map (summaryDelta Z m)=rs.map (fun _=>star) := by
    apply List.map_congr_left; intro r h
    obtain ⟨hr,ho,hw⟩ := hr r h
    exact delta_far Z regular_Z hr hw ho
  rw [h,cat_star_map rs hne]

private theorem far_ids {m s t : ℕ} (hm : 15≤m) (hs : s=5 ∧ t=1 ∨ s=3 ∧ t=3) :
    ids (m-7) s t ≠ [] ∧ (∀ r∈ids (m-7) s t,3≤r ∧ r%2=1 ∧ 7≤m-r) := by
  constructor
  · have h : s∈ids (m-7) s t := by
      rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [ids] <;> omega
    intro e; simp [e] at h
  · intro r h
    simp [ids] at h
    rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

/-- The central cuts are internal to the seven near-terminal groups and
the isolated middle. In particular no retained B cut outside this window can
interleave two central cuts. -/
theorem central_occurs {m : ℕ} (hm : 15≤m) (h3 : m%3=0) :
    (centralEdges m).Sublist (originalEdges (core m)) := by
  have ha := far_ids hm (s:=5) (t:=1) (by decide)
  have hd := far_ids hm (s:=3) (t:=3) (by decide)
  have hp : profile (prefixRows m)=star := invisible ha.1 ha.2
  have hs : profile (suffixRows m)=star := invisible (by simpa using hd.1)
    (fun r h=>hd.2 r (List.mem_reverse.mp h))
  have hc := central_low hm h3
  rw [split_core m (by omega)] at hc
  change (centralEdges m).Sublist (edgeList (trace cutoff (prefixRows m++core m++suffixRows m))) at hc
  rw [trace_append,trace_append] at hc
  change (centralEdges m).Sublist (edgeList (join (join (profile (prefixRows m)) (profile (core m))) (profile (suffixRows m)))) at hc
  rw [hp,hs,edgeList_join_star,edgeList_star_join] at hc
  exact hc.trans (kept_edges _)

end FibRun.Hamilton.CutBlocks
