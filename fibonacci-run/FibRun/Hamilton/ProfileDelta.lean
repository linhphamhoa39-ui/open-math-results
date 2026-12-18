import FibRun.Hamilton.ProfileRows

namespace FibRun.Hamilton.LowProfile

private theorem run_all (f : ℕ → Summary) (hf : ∀ j,1≤j→f j=star) (n : ℕ) (hn : 1≤n) :
    run n f=star := by
  induction n,hn using Nat.le_induction with
  | base => rw [show 1=0+1 from rfl,run_succ,run_zero,hf 1 (by decide),none_join]
  | succ n hn ih => rw [run_succ,hf (n+1) (by omega),ih,join_star]

private theorem revRun_all (f : ℕ → Summary) (hf : ∀ j,1≤j→f j=star) (n : ℕ) (hn : 1≤n) :
    revRun n f=star := by
  induction n,hn using Nat.le_induction with
  | base => rw [show 1=0+1 from rfl,revRun_succ,revRun_zero,hf 1 (by decide),join_none]
  | succ n hn ih => rw [revRun_succ,hf (n+1) (by omega),ih,join_star]

def firstGroup (z : ℕ → List ℤ) (l a b : ℕ) :=
  join (run a (fun j => facing j (slab z (l+1) j))) (backwards (run b (fun j => facing j (slab z l j))))

def terminalPair (z : ℕ → List ℤ) (mode : Bool) (j : ℕ) :=
  facing (if mode then j-1 else j) (join (slab z 0 (j+1)) (slab z 1 j))

def lastMinusOne (z : ℕ → List ℤ) (mode : Bool) (k mid : ℕ) :=
  let base := join (run k (slab z 2 ·)) (join (slab z 1 mid) (backwards (run k (terminalPair z mode))))
  if mode then join base (slab z 0 1) else base

def lastMinusTwo (z : ℕ → List ℤ) (a b : ℕ) :=
  join (run a (fun j => facing (j-1) (slab z 3 j))) (backwards (run b (slab z 2 ·)))

def lastGroup (z : ℕ → List ℤ) (a b : ℕ) :=
  join (run a (slab z 1 ·)) (backwards (run b (slab z 0 ·)))

def pairedRow (z : ℕ → List ℤ) (l j : ℕ) :=
  facing j (join (slab z l (j+1) .tail) (slab z (l+1) j))

def lastOrdinary (z : ℕ → List ℤ) (l a : ℕ) :=
  join (run (a+1) (fun j=>slab z l j .first)) (join (revRun a (pairedRow z l)) (slab z l 1 .tail))

def summaryDelta (z : ℕ → List ℤ) (m r : ℕ) : Summary :=
  if r=3 then slab z (m-3) 1 else
  if r%4=1 ∧ r≠m-1 then firstGroup z (m-r) ((r-3)/2) ((r-1)/2) else
  if r=m-1 then lastMinusOne z (r%4=1) ((m-4)/2) ((m-2)/2) else
  if r=m-2 then lastMinusTwo z ((m-5)/2) ((m-3)/2) else
  if r=m then lastGroup z ((m-3)/2) ((m-1)/2) else lastOrdinary z (m-r) ((r-3)/2)

theorem ep_delta (z : ℕ → List ℤ) (m r : ℕ) : ep z (OneGray.delta m r)=summaryDelta z m r := by
  simp only [OneGray.delta,Id.run,pure,bind,summaryDelta,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne]
  split_ifs <;> simp_all [firstGroup,lastMinusOne,lastMinusTwo,lastGroup,lastOrdinary,
    terminalPair,pairedRow,ep_parts,ep_append,ep_orient,ep_rev,ep_block_orient,ep_prefixed,
    run,revRun,List.map_map,List.map_append,List.map_reverse,cat_append,Function.comp_def]
  all_goals (simp [cat,terminalPair,pairedRow]; rfl)

private theorem paired_index (z : ℕ → List ℤ) (hz : regular z) (l j : ℕ) (hj : 7≤j) :
    pairedRow z l j=star := by
  have high := slab_all_high z hz (l+1) j (high_of_index hj)
  have dull := slab_tail_dull z hz l (j+1) (high_of_index (by omega))
  simp only [pairedRow,high,(join_star_of_dull dull).1,facing_star]

private theorem terminal_index (z : ℕ → List ℤ) (hz : regular z) (mode : Bool) (j : ℕ) (hj : 7≤j) :
    terminalPair z mode j=star := by
  simp only [terminalPair,slab_all_high z hz _ (j+1) (high_of_index (by omega)),
    slab_all_high z hz _ j (high_of_index hj),join_star,facing_star]

/-- Once the group has enough rows, adding four zero positions adds only
invisible large-index rows at the already-invisible ends of row loops. -/
theorem delta_shift (z : ℕ → List ℤ) (hz : regular z) {m r : ℕ} (hr : 25≤r) (hm : r≤m) :
    summaryDelta z (m+4) (r+4)=summaryDelta z m r := by
  have hr3 : r≠3 := by omega
  have hr4 : r+4≠3 := by omega
  have hmod : (r+4)%4=r%4 := by omega
  have hm1 : r+4=m+4-1 ↔ r=m-1 := by omega
  have hne : r+4≠m+4-1 ↔ r≠m-1 := not_congr hm1
  have hm2 : r+4=m+4-2 ↔ r=m-2 := by omega
  have hm0 : r+4=m+4 ↔ r=m := by omega
  have hsub : m+4-(r+4)=m-r := by omega
  simp only [summaryDelta,if_neg hr3,if_neg hr4,hmod,hne,hm1,hm2,hm0,hsub]
  have rc (f : ℕ → Summary) (hf : ∀ j,7≤j→f j=star) (a b : ℕ) (ha : 7≤a) (hb : 7≤b) :
      run a f=run b f := (run_stable f hf a ha).trans (run_stable f hf b hb).symm
  have rr (f : ℕ → Summary) (hf : ∀ j,7≤j→f j=star) (a b : ℕ) (ha : 7≤a) (hb : 7≤b) :
      revRun a f=revRun b f := (revRun_stable f hf a ha).trans (revRun_stable f hf b hb).symm
  have hf (l j : ℕ) (h : 7≤j) := slab_all_high z hz l j (high_of_index h)
  have oface (l : ℕ) (idx : ℕ → ℕ) := rc (fun j => facing (idx j) (slab z l j))
    (fun j hj => by change facing _ (slab z l j)=star; rw [hf l j hj,facing_star])
  have ofull (l : ℕ) := rc (fun j => slab z l j) (hf l)
  have ofirst (l : ℕ) := rc (fun j => slab z l j .first) (fun j hj => slab_first_high z hz l j (high_of_index hj))
  by_cases h : r%4=1 ∧ r≠m-1
  · simp only [if_pos h,firstGroup]
    rw [oface (m-r+1) (fun j=>j) ((r+4-3)/2) ((r-3)/2) (by omega) (by omega),oface (m-r) (fun j=>j) ((r+4-1)/2) ((r-1)/2) (by omega) (by omega)]
  simp only [if_neg h]
  by_cases h1 : r=m-1
  · simp only [if_pos h1,lastMinusOne]
    rw [ofull 2 _ ((m-4)/2) (by omega) (by omega),
      rc _ (terminal_index z hz _) _ ((m-4)/2) (by omega) (by omega),
      hf 1 ((m+4-2)/2) (by omega),hf 1 ((m-2)/2) (by omega)]
  simp only [if_neg h1]
  by_cases h2 : r=m-2
  · simp only [if_pos h2,lastMinusTwo]
    rw [oface 3 (fun j=>j-1) _ ((m-5)/2) (by omega) (by omega),ofull 2 _ ((m-3)/2) (by omega) (by omega)]
  simp only [if_neg h2]
  by_cases h0 : r=m
  · simp only [if_pos h0,lastGroup]
    rw [ofull 1 _ ((m-3)/2) (by omega) (by omega),ofull 0 _ ((m-1)/2) (by omega) (by omega)]
  simp only [if_neg h0,lastOrdinary]
  rw [ofirst (m-r) _ ((r-3)/2+1) (by omega) (by omega),
    rr _ (paired_index z hz (m-r)) _ ((r-3)/2) (by omega) (by omega)]

theorem delta_far (z : ℕ → List ℤ) (hz : regular z) {m r : ℕ} (hr : 3≤r)
    (hd : 7≤m-r) (odd : r%2=1) : summaryDelta z m r=star := by
  have ha (l j : ℕ) (hl : 7≤l) (hj : 1≤j) := slab_all_high z hz l j (high_of_width hl hj)
  have hh (l j : ℕ) (hl : 7≤l) (hj : 1≤j) := slab_first_high z hz l j (high_of_width hl hj)
  have hdull (l j : ℕ) (hl : 7≤l) (hj : 1≤j) := slab_tail_dull z hz l j (high_of_width hl hj)
  have hf (l : ℕ) (i : ℕ → ℕ) (hl : 7≤l) (n : ℕ) (h : 1≤n) :
      run n (fun j => facing (i j) (slab z l j))=star :=
    run_all _ (fun j hj => by rw [ha l j hl hj,facing_star]) _ h
  have hfirst (l n : ℕ) (hl : 7≤l) (hn : 1≤n) :
      run n (fun j =>slab z l j .first)=star := run_all _ (fun j hj => hh l j hl hj) _ hn
  have hpair (l n : ℕ) (hl : 7≤l) (h : 1≤n) : revRun n (pairedRow z l)=star :=
    revRun_all _ (fun j hj => by
      rw [pairedRow,ha (l+1) j (by omega) hj,(join_star_of_dull (hdull l (j+1) hl (by omega))).1,facing_star]) _ h
  have hn1 : r≠m-1 := by omega
  have hn2 : r≠m-2 := by omega
  have hn : r≠m := by omega
  simp only [summaryDelta,hn1,hn2,hn,not_false_eq_true,and_true,if_false]
  split_ifs with h3 h4
  · subst r; exact ha _ _ hd (by decide)
  · unfold firstGroup
    simp (disch := omega) only [hf,backwards_star,join_star]
  · unfold lastOrdinary
    simp (disch := omega) only [hfirst,hpair]
    rw [(join_star_of_dull (hdull _ 1 hd (by decide))).2,join_star]

theorem delta_period (z : ℕ → List ℤ) (hz : regular z) {m r : ℕ} (hm : 32≤m)
    (hr : 3≤r) (hl : r≤m) (ho : r%2=1) :
    summaryDelta z (m+4) (r+4)=summaryDelta z m r := by
  by_cases h : 25≤r
  · exact delta_shift z hz h hl
  · rw [delta_far z hz (by omega) (by omega) (by omega),delta_far z hz hr (by omega) ho]

end FibRun.Hamilton.LowProfile
