import ResetThreshold.GapBasic

namespace ResetThreshold.Gap

/-- A single word with the stated length identifies both signed states. -/
private def Merges (j k t x y d : ℤ) :=
  ∃ w, walk j k t w x = walk j k t w y ∧ (w.length : ℤ) = d

private theorem prepend {j k t x y x' y' d : ℤ} (h : Merges j k t x y d) (c : Bool)
    (hx : act j k t c x'=x) (hy : act j k t c y'=y) : Merges j k t x' y' (d+1) := by
  obtain ⟨w,he,hl⟩ := h
  refine ⟨c::w,?_,by simp [hl]⟩
  change walk j k t w (act j k t c x') = walk j k t w (act j k t c y')
  rwa [hx,hy]

private theorem swap {j k t x y d : ℤ} (h : Merges j k t x y d) : Merges j k t y x d := by
  obtain ⟨w,he,hl⟩ := h
  exact ⟨w,he.symm,hl⟩

/-- Follow one sequence of reverse edges, keeping the actual word witness. -/
private theorem corridor {j k t d m n : ℤ} (x y : ℤ → ℤ) (hmn : m≤n)
    (h0 : Merges j k t (x m) (y m) d)
    (step : ∀ i : ℤ, m ≤ i → i < n → ∃ c, act j k t c (x (i+1))=x i ∧ act j k t c (y (i+1))=y i) :
    Merges j k t (x n) (y n) (d+(n-m)) := by
  have h := Int.le_induction (P := fun i => i ≤ n → Merges j k t (x i) (y i) (d+(i-m))) (m:=m) ?_ ?_ n hmn
  · exact h le_rfl
  · simpa using (fun _ : m≤n => h0)
  · intro i hmi ih hin
    obtain ⟨c,hx,hy⟩ := step i hmi (by omega)
    convert prepend (ih (by omega)) c hx hy using 1; omega

private def reflected (t d : ℤ) := if d≤t then 1-d else d-2*t

/-- Advance up the upper arm while the other coordinate reflects at the lower endpoint. -/
private theorem reflect_step {j k t d : ℤ} (hk : 2≤k) (hc : 2*t≤j+2*k)
    (hd : 2≤d) (hu : d<2*t) :
    let c := decide (d%2=1)
    act j k t c (d+1-1)=d-1 ∧ act j k t c (reflected t (d+1))=reflected t d := by
  by_cases hp : d%2=1
  · simp only [hp,decide_true]; constructor <;> simp only [act,reflected,if_true,min_def,max_def] <;> split_ifs <;> omega
  · simp only [hp,decide_false]; constructor <;> simp only [act,reflected,Bool.false_eq_true,if_false,min_def,max_def] <;> split_ifs <;> omega

private theorem diagonal {j k t v : ℤ} (hj : 2≤j) (hk : 2≤k) (ht : 2*k≤t)
    (hc : 2*t≤j+2*k) (hv : 0≤v) (hv' : v≤t-1) :
    Merges j k t (2*t-1-v) v (2*t+v) := by
  have ha : Merges j k t (2*k-1) 0 1 := by
    refine ⟨[false],?_,by decide⟩
    change act j k t false (2*k-1)=act j k t false 0
    simp only [act,Bool.false_eq_true,if_false,min_def,max_def]; split_ifs <;> omega
  have htwo : Merges j k t 1 (-1) 2 := by
    exact prepend (swap ha) true (by simp [act]) (by simp [act])
  have h0 : Merges j k t (2*t-1) 0 (2*t) := by
    have h := corridor (j:=j) (k:=k) (t:=t) (m:=2) (n:=2*t) (d:=2)
      (fun i => i-1) (reflected t) (by omega) (by simpa [reflected,show (2:ℤ)≤t by omega] using htwo)
      (fun _ h₁ h₂ => ⟨_,reflect_step hk hc h₁ h₂⟩)
    simpa [reflected,show ¬2*t≤t by omega] using h
  have h := corridor (j:=j) (k:=k) (t:=t) (m:=0) (n:=v) (d:=2*t) (fun i => 2*t-1-i) id hv
    (by simpa using h0) ?_
  · simpa using h
  · intro i hi hi'
    by_cases hp : i%2=0
    · refine ⟨true,?_,?_⟩ <;> simp only [id,act,if_true,min_def,max_def] <;> split_ifs <;> omega
    · refine ⟨false,?_,?_⟩ <;> simp only [id,act,Bool.false_eq_true,if_false,min_def,max_def] <;> split_ifs <;> omega

/-- The exceptional preimage of the upper state `2*k-1` enters a reflected lower-arm path. -/
private theorem short_branch {j k t : ℤ} (hj : 2≤j) (hk : 2≤k) (ht : 2*k≤t)
    (hc : 2*(t-k)≤j) (hs : j<4*(t-k)) :
    ∃ x, inside j k t x ∧ x≠j+2*k ∧ Merges j k t x (j+2*k) (answer j k t) := by
  let i := t-k
  let n := j+2*k-(2*i+1)
  have hc' : 2*t≤j+2*k := by omega
  have h := diagonal (v:=2*k-1) hj hk ht hc' (by omega) (by omega)
  have h0 : Merges j k t (2*i+1) (-1) (2*t+2*k) := by
    have h' := prepend (x':=2*i+1) (y':= -1) h true (by
      simp only [act,if_true,min_def,max_def]; dsimp [i]; split_ifs <;> omega) (by simp [act])
    convert h' using 1 <;> omega
  have hn : 0≤n := by dsimp [n,i]; omega
  have hb : n≤2*t-2 := by dsimp [n,i]; omega
  have h' := corridor (j:=j) (k:=k) (t:=t) (m:=0) (n:=n) (d:=2*t+2*k)
    (fun s => 2*i+1+s) (fun s => reflected t (s+2)) hn (by
      simpa [reflected,show (2:ℤ)≤t by omega] using h0) ?_
  · refine ⟨reflected t (n+2),?_,?_,?_⟩
    · simp only [inside,reflected]; split_ifs <;> constructor <;> omega
    · simp only [reflected]; split_ifs <;> omega
    · convert swap h' using 1 <;> simp only [n,i,answer,if_pos hs,sub_zero,add_zero] <;> omega
  · intro s hs0 hsn
    have hy := (reflect_step (d:=s+2) hk hc' (by omega) (by omega)).2
    refine ⟨decide ((s+2)%2=1),?_,by simpa [add_assoc,add_comm,add_left_comm] using hy⟩
    dsimp [n,i] at hsn ⊢
    by_cases hp : (s+2)%2=1 <;> simp only [hp,decide_true,decide_false,act,Bool.false_eq_true,if_false,if_true,min_def,max_def] <;> split_ifs <;> omega

/-- For a long upper arm, the other branch enters the translated pair `(2*(t-k),0)`. -/
private theorem long_branch {j k t : ℤ} (hj : 2≤j) (hk : 2≤k) (ht : 2*k≤t)
    (hc : 2*(t-k)≤j) (hs : ¬j<4*(t-k)) :
    ∃ x, inside j k t x ∧ x≠j+2*k ∧ Merges j k t x (j+2*k) (answer j k t) := by
  let i := t-k
  let n := j+2*k-2*i
  let d := 2*t+2*k+(if t=2*k then 0 else 1)
  have hc' : 2*t≤j+2*k := by omega
  have h0 : Merges j k t (2*i) 0 d := by
    by_cases he : t=2*k
    · have h := swap (diagonal (v:=2*k-1) hj hk ht hc' (by omega) (by omega))
      have h' := prepend (x':=2*i) (y':=0) h false (by
        simp only [act,Bool.false_eq_true,if_false,min_def,max_def]; dsimp [i]; split_ifs <;> omega) (by simp [act]; omega)
      convert h' using 1 <;> simp [d,he] <;> omega
    · have h := diagonal (v:=2*k) hj hk ht hc' (by omega) (by omega)
      have h' := prepend (x':=2*i) (y':=0) h false (by
        simp only [act,Bool.false_eq_true,if_false,min_def,max_def]; dsimp [i]; split_ifs <;> omega) (by simp [act])
      convert h' using 1 <;> simp [d,he] <;> omega
  have hn : 0≤n := by dsimp [n,i]; omega
  have h' := corridor (j:=j) (k:=k) (t:=t) (m:=0) (n:=n) (d:=d)
    (fun s => 2*i+s) id hn (by simpa using h0) ?_
  · refine ⟨n,?_,?_,?_⟩
    · dsimp [inside,n,i]; constructor <;> omega
    · dsimp [n,i]; omega
    · convert swap h' using 1 <;> simp only [n,i,d,answer,if_neg hs,sub_zero] <;> (try split_ifs) <;> omega
  · intro s hs0 hsn
    dsimp [n,i] at hsn ⊢
    by_cases hp : s%2=0
    · refine ⟨true,?_,?_⟩ <;> simp only [id,act,if_true,min_def,max_def] <;> split_ifs <;> omega
    · refine ⟨false,?_,?_⟩ <;> simp only [id,act,Bool.false_eq_true,if_false,min_def,max_def] <;> split_ifs <;> omega

/-- A path from the far upper endpoint merges it with another valid state in the stated length. -/
theorem merge_exists {j k t : ℤ} (hj : 2≤j) (hk : 2≤k) (ht : 2*k≤t) (hc : 2*(t-k)≤j) :
    ∃ x w, inside j k t x ∧ x≠j+2*k ∧ walk j k t w x=walk j k t w (j+2*k) ∧
      (w.length : ℤ)=answer j k t := by
  have h := if hs : j<4*(t-k) then short_branch hj hk ht hc hs else long_branch hj hk ht hc hs
  obtain ⟨x,hx,hn,w,hw,hl⟩ := h
  exact ⟨x,w,hx,hn,hw,hl⟩

end ResetThreshold.Gap
