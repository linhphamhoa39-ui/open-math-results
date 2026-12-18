import FibRun.Hamilton.ProfileDelta

namespace FibRun.Hamilton.LowProfile

def ids (m start rem : ℕ) :=
  (List.range (m+1)).filter (fun r => decide (start≤r ∧ r%4=rem))

theorem ids_succ (m s t : ℕ) :
    ids (m+1) s t = ids m s t ++ (if s≤m+1 ∧ (m+1)%4=t then [m+1] else []) := by
  unfold ids
  rw [@List.range_succ (m+1),List.filter_append]
  by_cases h : s≤m+1 ∧ (m+1)%4=t
  · simp only [List.filter_cons,h,decide_true,if_true,List.filter_nil,true_and]
  · simp only [List.filter_cons,h,decide_false,Bool.false_eq_true,if_false,List.filter_nil]

theorem ids_shift (m s t : ℕ) (hs : s=5 ∧ t=1 ∨ s=3 ∧ t=3) (hm : 5≤m) :
    ids (m+4) s t = s :: (ids m s t).map (·+4) := by
  induction m,hm using Nat.le_induction with
  | base => rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  | succ m hm ih =>
    rw [show m+1+4=m+4+1 by omega,ids_succ,ih,ids_succ,List.map_append]
    have hh : (s≤m+4+1 ∧ (m+4+1)%4=t) ↔ (s≤m+1 ∧ (m+1)%4=t) := by
      rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    simp only [hh]
    split <;> simp [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]

def ascPart (z : ℕ → List ℤ) (m : ℕ) :=
  cat ((ids m 5 1).map (summaryDelta z m))

def descPart (z : ℕ → List ℤ) (m : ℕ) :=
  cat ((ids m 3 3).reverse.map (summaryDelta z m))

private theorem ids_ok {m s t r : ℕ} (h : r∈ids m s t) : r≤m ∧ s≤r ∧ r%4=t := by
  simpa [ids,Nat.lt_succ_iff] using h

private theorem reduce_map (z : ℕ → List ℤ) (hz : regular z) (m : ℕ) (hm : 32≤m)
    (s t : ℕ) (hs : s=5 ∧ t=1 ∨ s=3 ∧ t=3) :
    ((ids m s t).map (·+4)).map (summaryDelta z (m+4)) = (ids m s t).map (summaryDelta z m) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro r h
  obtain ⟨hl,hr,ho⟩ := ids_ok h
  apply delta_period z hz hm _ hl _ <;> rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem asc_period (z : ℕ → List ℤ) (hz : regular z) (m : ℕ) (hm : 32≤m) :
    ascPart z (m+4)=ascPart z m := by
  unfold ascPart
  rw [ids_shift m 5 1 (by decide) (by omega),List.map_cons,reduce_map z hz m hm _ _ (by decide)]
  have h₁ : summaryDelta z (m+4) 5=star := delta_far z hz (by decide) (by omega) (by decide)
  have h₂ : summaryDelta z m 5=star := delta_far z hz (by decide) (by omega) (by decide)
  have hlist := ids_shift (m-4) 5 1 (by decide) (by omega)
  rw [show m-4+4=m by omega] at hlist
  rw [hlist,List.map_cons,h₁,h₂]
  change join star (join star _)=join star _
  rw [←join_assoc,join_star]

theorem desc_period (z : ℕ → List ℤ) (hz : regular z) (m : ℕ) (hm : 32≤m) :
    descPart z (m+4)=descPart z m := by
  unfold descPart
  rw [ids_shift m 3 3 (by decide) (by omega)]
  simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.map_reverse,
    reduce_map z hz m hm 3 3 (by decide),cat_append]
  have h₁ : summaryDelta z (m+4) 3=star := delta_far z hz (by decide) (by omega) (by decide)
  have h₂ : summaryDelta z m 3=star := delta_far z hz (by decide) (by omega) (by decide)
  have hlist := ids_shift (m-4) 3 3 (by decide) (by omega)
  rw [show m-4+4=m by omega] at hlist
  rw [hlist]
  simp only [List.map_cons,List.reverse_cons,cat_append,h₁,h₂,show cat [star]=star from rfl,
    join_assoc,join_star]

def center (m : ℕ) := if m%4=0 then profile [1,0] else profile [0]

theorem full_groups {m : ℕ} (hm : 4≤m) :
    profile (Z m)=join (ascPart Z m) (join (center m) (descPart Z m)) := by
  rw [Z_eq (by omega)]
  change ep Z (OneGray.zeroRule m)=_
  have h₁ : ¬m≤2 := by omega
  have h₂ : m≠3 := by omega
  simp only [OneGray.zeroRule,Id.run,pure,bind,if_neg h₁,if_neg h₂,ep_parts,
    List.map_append,List.map_map,List.map_reverse,cat_append,Function.comp_def,ep_delta]
  rw [join_assoc]
  split <;> simp_all [ascPart,descPart,ids,center,List.map_map,Function.comp_def,ep_delta,ep,
    OneGray.Expr.literal,profile,trace,cat,cutoff,singleton,join,pair]

theorem profile_period {m : ℕ} (hm : 32≤m) (hz : regular Z) : profile (Z (m+4))=profile (Z m) := by
  rw [full_groups (by omega),full_groups (by omega),asc_period Z hz m hm,desc_period Z hz m hm]
  have h : (m+4)%4=m%4 := by omega
  simp only [center,h]

end FibRun.Hamilton.LowProfile
