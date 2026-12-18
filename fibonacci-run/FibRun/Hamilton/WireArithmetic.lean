import FibRun.Hamilton.BridgeOrder

namespace FibRun.Hamilton.Schedule

/-- Follow the new edges up to the successive pivots, with the following exit
serving as the start of the next new edge. -/
def Wire (q : ℕ) (x : ℤ) : List Tag → ℤ → Prop
  | [],y => x=y
  | t::ts,y => BitEdge x (word q (.pivot t)) ∧ Wire q (word q (.exit t)) ts y

theorem Wire.append {q : ℕ} {l k : List Tag} {x y z : ℤ} (h : Wire q x l y) (g : Wire q y k z) :
    Wire q x (l++k) z := by
  induction l generalizing x with
  | nil => change x=y at h; subst x; exact g
  | cons t l ih => exact ⟨h.1,ih h.2⟩

def phaseA (i : ℕ) : ℕ := match i%4 with | 0 => 2 | 1 => 3 | 2 => 1 | _ => 0
def phaseB (i : ℕ) : ℕ := match i%4 with | 0 => 72 | 1 => 73 | 2 => 72 | _ => 64

theorem phasesA (i : ℕ) : aTail (11+3*i)=(phaseA i,phaseA (i+1)) := by
  have h : (11+3*i)%12=(11+3*(i%4))%12 := by
    rw [show 11+3*i=(11+3*(i%4))+12*(i/4) by omega]; simp
  have e : (i+1)%4=(i%4+1)%4 := by omega
  have hl : i%4<4 := Nat.mod_lt _ (by decide)
  interval_cases k : i%4 <;> simp [aTail,phaseA,h,e,k]

theorem phasesB (t : ℕ) : bTail t=(phaseB t,phaseB (t+1)) := by
  have e : (t+1)%4=(t%4+1)%4 := by omega
  have hl : t%4<4 := Nat.mod_lt _ (by decide)
  interval_cases k : t%4 <;> simp [bTail,phaseB,e,k]

theorem boundA (i : ℕ) : phaseA i<2^(11+3*i) := by
  have h : (2:ℕ)^11≤2^(11+3*i) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold phaseA; split <;> omega

theorem V_tower (w h : ℕ) : V (w+3*h)=tower w h (V w) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [show w+3*(h+1)=(w+3*h)+3 by omega,V,tower,ih]

private theorem tower_bound (L h u : ℕ) (hu : u<2^L) : tower L h u<2^(L+3*h) := by
  induction h with
  | zero => simpa [tower] using hu
  | succ h ih =>
    rw [tower,show L+3*(h+1)=L+3*h+3 by omega,pow_add (2:ℕ) (L+3*h) 3]
    omega

/-- Remove the greatest of the regularly spaced one-bits. -/
theorem erase_high (L h u : ℕ) (hu : u<2^L) :
    BitEdge (tower L (h+1) u) (tower L h u) := by
  have b := tower_bound L h u hu
  have e := bitEdge_toggle 0 (L+3*h) (x:=(tower L h u:ℤ)) (by positivity) (by exact_mod_cast b)
  simpa [tower] using bitEdge_symm e

def aSteps (i : ℕ) := (List.range i).map (fun j=>Tag.a (11+3*j))
def bSteps (q t : ℕ) := (List.range t).map (fun j=>Tag.b (12+3*(q-j)))

theorem bSteps_all (q : ℕ) : bSteps q (q+1)=suffixB q := by
  apply List.ext_getElem
  · simp [bSteps,suffixB]
  · intro i h₁ h₂
    simp [bSteps,suffixB,List.getElem_reverse]

theorem a_step {q i : ℕ} (hi : i<q) :
    Wire q (tower 11 (q+1) 2) (aSteps i)
      (tower (11+3*i) (q-i+1) (phaseA i)) →
    Wire q (tower 11 (q+1) 2) (aSteps (i+1))
      (tower (11+3*(i+1)) (q-(i+1)+1) (phaseA (i+1))) := by
  intro prev
  rw [aSteps,List.range_succ,List.map_append]
  apply prev.append
  change BitEdge _ (tower ((11+3*i)+3) ((13+3*q-2-(11+3*i))/3) (aTail (11+3*i)).1) ∧
    (tower ((11+3*i)+3) ((13+3*q-2-(11+3*i))/3) (aTail (11+3*i)).2:ℤ)=_
  rw [phasesA,show (13+3*q-2-(11+3*i))/3=q-i by omega,
    show 11+3*(i+1)=(11+3*i)+3 by omega,show q-(i+1)+1=q-i by omega]
  exact ⟨erase_low _ _ _ (boundA i),rfl⟩

theorem a_steps (q i : ℕ) (hi : i≤q) :
    Wire q (tower 11 (q+1) 2) (aSteps i) (tower (11+3*i) (q-i+1) (phaseA i)) := by
  induction i with
  | zero => rfl
  | succ i ih => exact a_step (by omega) (ih (by omega))

private theorem a_entry (q : ℕ) :
    Wire q (word q .start) [.a8,.a5] (tower 11 (q+1) 2) := by
  change BitEdge (V (13+3*q+1)) (tower 11 ((13+3*q-10)/3) 36) ∧
    BitEdge (tower 11 ((13+3*q-10)/3) 32) (tower 11 ((13+3*q-10)/3) 0) ∧ _=_
  rw [show 13+3*q+1=11+3*(q+1) by omega,V_tower,show (13+3*q-10)/3=q+1 by omega]
  exact ⟨tower_edge _ _ _ _ (by decide) (by decide) ⟨8,by decide⟩,
    tower_edge _ _ _ _ (by decide) (by decide) ⟨5,by decide⟩,by change (tower 11 ((13+3*q-10)/3) 2:ℤ)=_; rw [show (13+3*q-10)/3=q+1 by omega]⟩

theorem A_prefix (q : ℕ) : Wire q (word q .start) (prefixA q) (tower (11+3*q) 1 (phaseA q)) := by
  simpa [prefixA,aSteps] using (a_entry q).append (a_steps q q (by omega))

private theorem beforeB (q : ℕ) : BitEdge (word q .stop) (word q (.pivot .b9)) ∧
    word q (.exit .b9)=(tower 12 (q+1) 72:ℤ) := by
  change BitEdge (V (13+3*q+2)) (tower 12 ((13+3*q-10)/3) 73) ∧ _=_
  rw [show 13+3*q+2=12+3*(q+1) by omega,V_tower,show (13+3*q-10)/3=q+1 by omega]
  exact ⟨tower_edge _ _ _ _ (by decide) (by decide) ⟨9,by decide⟩,by change (tower 12 ((13+3*q-10)/3) 72:ℤ)=_; rw [show (13+3*q-10)/3=q+1 by omega]⟩

theorem b_value (q t : ℕ) (ht : t≤q) :
    turnWords (13+3*q) (.b (12+3*(q-t)))=
      (tower 12 (q-t) (phaseB t),tower 12 (q-t) (phaseB (t+1))) := by
  by_cases eq : t=q
  · subst t
    have hn : (13+3*q)%12=1+3*(q%4) := by omega
    have he : (q+1)%4=(q%4+1)%4 := by omega
    have hl : q%4<4 := Nat.mod_lt _ (by decide)
    interval_cases r : q%4 <;> simp [turnWords,central,tower,phaseB,hn,he,r]
  · have e : 12+3*(q-t) ≠12 := by omega
    have h : (13+3*q-1-(12+3*(q-t)))/3=t := by omega
    simp only [turnWords,if_neg e,h,phasesB]
    change (tower 12 ((12+3*(q-t)-12)/3) _,tower 12 ((12+3*(q-t)-12)/3) _)=_
    rw [show (12+3*(q-t)-12)/3=q-t by omega]

theorem b_steps (q t : ℕ) (ht : t≤q+1) :
    Wire q (tower 12 (q+1) 72) (bSteps q t) (tower 12 (q+1-t) (phaseB t)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have old := ih (by omega)
    rw [bSteps,List.range_succ,List.map_append]
    apply old.append
    change BitEdge _ ((turnWords (13+3*q) (.b (12+3*(q-t)))).1:ℤ) ∧
      ((turnWords (13+3*q) (.b (12+3*(q-t)))).2:ℤ)=_
    rw [b_value q t (by omega),show q+1-t=q-t+1 by omega,show q+1-(t+1)=q-t by omega]
    exact ⟨erase_high 12 (q-t) (phaseB t) (by unfold phaseB; split <;> decide),rfl⟩

theorem B_sweep (q : ℕ) : Wire q (word q .stop) (.b9::suffixB q) (phaseB (q+1)) := by
  obtain ⟨e,h⟩ := beforeB q
  refine ⟨e,?_⟩
  rw [h,←bSteps_all]
  simpa [tower] using b_steps q (q+1) (by omega)

end FibRun.Hamilton.Schedule
