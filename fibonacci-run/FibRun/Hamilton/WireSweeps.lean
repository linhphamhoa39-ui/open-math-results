import FibRun.Hamilton.WireArithmetic

namespace FibRun.Hamilton.Schedule

def finalA (q : ℕ) : ℕ :=
  match q%4 with | 0=>65 | 1=>8 | 2=>66 | _=>64

private theorem terminal (q : ℕ) :
    (turnWords (13+3*q) .aLast).1=phaseA q ∧
    Wire q (word q (.exit .aLast)) (suffixA q).tail (finalA q) ∧
    BitEdge (finalA q) (phaseB (q+1)) := by
  have hn : (13+3*q)%12=1+3*(q%4) := by omega
  have he : (q+1)%4=(q%4+1)%4 := by omega
  have hl : q%4<4 := Nat.mod_lt _ (by decide)
  interval_cases k : q%4 <;>
    simp [Wire,word,turnWords,central,suffixA,phaseA,phaseB,finalA,hn,he,k] <;>
    repeat' apply And.intro
  all_goals first
      | exact ⟨1,by decide⟩ | exact ⟨4,by decide⟩ | exact ⟨6,by decide⟩ | exact ⟨3,by decide⟩

theorem A_sweep (q : ℕ) : Wire q (word q .start) (prefixA q++suffixA q) (finalA q) := by
  apply (A_prefix q).append
  have hs : suffixA q=.aLast::(suffixA q).tail := by unfold suffixA; split <;> rfl
  rw [hs]
  obtain ⟨h,h',_⟩ := terminal q
  refine ⟨?_,h'⟩
  change BitEdge _ ((turnWords (13+3*q) .aLast).1:ℤ)
  rw [h]
  exact erase_low (11+3*q) 0 (phaseA q) (boundA q)

theorem new_edges (q : ℕ) :
    ∃ a b : ℤ, Wire q (word q .start) (prefixA q++suffixA q) a ∧
      Wire q (word q .stop) (.b9::suffixB q) b ∧ BitEdge a b :=
  ⟨_,_,A_sweep q,B_sweep q,(terminal q).2.2⟩

end FibRun.Hamilton.Schedule
