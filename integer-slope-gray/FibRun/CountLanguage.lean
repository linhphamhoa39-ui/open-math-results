import FibRun.CountDegreeTwo

namespace FibRun.RunCount

/-- The run-constrained words factor into free zeros and the blocks `1^(n+1)0^(n+2)`. -/
inductive Padded : List Bool → Prop where
  | nil : Padded []
  | zero {w} : Padded w → Padded (false::w)
  | block (n : ℕ) {w} : Padded w →
      Padded (List.replicate (n+1) true ++ List.replicate (n+2) false ++ w)

private theorem zeros_read (n : ℕ) (w : List Bool) :
    accepts (.zeros n) (List.replicate (n+1) false ++ w) = accepts .free w := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, accepts, step] using ih

private theorem ones_read (a r : ℕ) (w : List Bool) :
    accepts (.ones a) (List.replicate r true ++ w) = accepts (.ones (a+r)) w := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
    simpa [List.replicate_succ,accepts,step,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (a+1)

private theorem zeros_inv (n : ℕ) (w : List Bool) (h : accepts (.zeros n) w = true) :
    ∃ t, w = List.replicate (n+1) false ++ t ∧ accepts .free t = true := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => contradiction
    | cons b w => cases b <;> simp_all [accepts,step]
  | succ n ih =>
    cases w with
    | nil => contradiction
    | cons b w =>
      cases b with
      | true => contradiction
      | false =>
        obtain ⟨t,ht,hf⟩ := ih w h
        exact ⟨t,by rw [List.replicate_succ]; simp [ht],hf⟩

private theorem ones_inv (a : ℕ) (w : List Bool) (h : accepts (.ones a) w = true) :
    ∃ r t, w = List.replicate r true ++ List.replicate (a+r+2) false ++ t ∧ accepts .free t = true := by
  induction w generalizing a with
  | nil => contradiction
  | cons b w ih =>
    cases b with
    | false =>
      obtain ⟨t,ht,hf⟩ := zeros_inv a w h
      exact ⟨0,t,by simp [List.replicate_succ,ht],hf⟩
    | true =>
      obtain ⟨r,t,ht,hf⟩ := ih (a+1) h
      refine ⟨r+1,t,?_,hf⟩
      rw [List.replicate_succ, List.cons_append, List.cons_append]
      simpa only [show a+(r+1)+2 = a+1+r+2 by omega] using congrArg (true::·) ht

theorem accepts_iff_padded (w : List Bool) : accepts .free w = true ↔ Padded w := by
  constructor
  · intro h
    have aux (n : ℕ) : ∀ v : List Bool, v.length = n → accepts .free v = true → Padded v := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro v hv ha
        cases v with
        | nil => exact .nil
        | cons b v =>
          cases b with
          | false => exact .zero (ih v.length (by simp at hv; omega) v rfl ha)
          | true =>
            obtain ⟨r,t,ht,hf⟩ := ones_inv 0 v ha
            simp only [Nat.zero_add] at ht
            have hn : t.length < n := by simp [ht] at hv; omega
            have hpad := Padded.block r (ih _ hn t rfl hf)
            simpa only [(show List.replicate (r+1) true = true::List.replicate r true from rfl),List.cons_append,ht] using hpad
    exact aux _ w rfl h
  · intro h
    induction h with
    | nil => rfl
    | zero _ ih => exact ih
    | block n _ ih =>
      rw [(show List.replicate (n+1) true = true::List.replicate n true from rfl), List.cons_append, List.cons_append]
      change accepts (.ones 0) _ = true
      rw [List.append_assoc,ones_read,Nat.zero_add,(show List.replicate (n+2) false = false::List.replicate (n+1) false from rfl),List.cons_append]
      change accepts (.zeros n) (List.replicate (n+1) false ++ _) = true
      rwa [zeros_read]

/-- Independent definition of adjacency by changing one coordinate. -/
theorem flips_spec {v w : List Bool} : v ∈ flips w ↔ AdjIn w v := by
  induction w generalizing v with
  | nil => cases v <;> constructor <;> intro h <;> cases h
  | cons b w ih =>
    cases v with
    | nil =>
      constructor
      · simp [flips]
      · intro h; cases h
    | cons c v =>
      simp only [flips,List.mem_cons,List.mem_map,List.cons.injEq]
      constructor
      · rintro (⟨rfl,rfl⟩|⟨u,hu,rfl,rfl⟩)
        · exact .head b _
        · exact .tail b (ih.mp hu)
      · intro h
        cases h with
        | head _ _ => exact Or.inl ⟨rfl,rfl⟩
        | tail b ha => exact Or.inr ⟨_,ih.mpr ha,rfl,rfl⟩

theorem flips_nodup (w : List Bool) : (flips w).Nodup := by
  induction w with
  | nil => simp [flips]
  | cons b w ih =>
    simp only [flips,List.nodup_cons,List.mem_map,List.cons.injEq]
    constructor
    · cases b <;> simp
    · exact ih.map (fun _ _ h => List.cons.inj h |>.2)

end FibRun.RunCount
