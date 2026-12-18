import OneGray.Order

namespace OneGray

/-- A zero-word rule may read only previously constructed widths. -/
def available (m : Nat) : Expr → Prop
  | .previousZ k => k<m
  | .previousW => False
  | .append a b => available m a ∧ available m b
  | .prepend _ x | .first x | .tail x | .rev x => available m x
  | _ => True

private theorem fold_available (m : Nat) (xs : List Expr) (e : Expr)
    (he : available m e) (hx : ∀ x∈xs,available m x) :
    available m (xs.foldl Expr.append e) := by
  induction xs generalizing e with
  | nil => exact he
  | cons x xs ih =>
    exact ih (e.append x) ⟨he,hx x (by simp)⟩ (fun y hy => hx y (by simp [hy]))

private theorem parts_available (m : Nat) (xs : List Expr) :
    (∀ x∈xs,available m x) → available m (parts xs) := fold_available m xs .empty trivial

@[simp] private theorem orient_available (m : Nat) (e : Expr) (i : Nat) :
    available m (orient e i) ↔ available m e := by
  unfold orient
  split <;> rfl

@[simp] private theorem block_available (m w j k : Nat) (e : Expr) :
    available m (block w j k e) ↔ available m e := Iff.rfl

@[simp] private theorem z_available (m w j k : Nat) :
    available m (prefixedZ w j k) ↔ k<m := Iff.rfl

private theorem mapped_available {α} (m : Nat) (xs : List α) (f : α→Expr)
    (hf : ∀ i ∈ xs,available m (f i)) : ∀ e ∈ xs.map f,available m e := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  exact hf i hi

theorem delta_available (m r : Nat) (hm : 4≤m) (h₁ : 3≤r) (h₂ : r≤m) :
    available m (delta m r) := by
  have k₀ : m-r<m := by omega
  have k₁ : m-r+1<m := by omega
  have small : 0<m ∧ 1<m ∧ 2<m ∧ 3<m := by omega
  simp only [delta,Id.run,pure,Bind.bind]
  split
  · simp; omega
  split
  · constructor <;> apply parts_available <;> apply mapped_available <;>
      intro j _ <;> simp [available,k₀,k₁]
  split
  · let js := upto ((m-4)/2)
    have left := mapped_available m js (fun j => prefixedZ (m-2) j 2)
      (by intro j _; simp [small])
    let pairs := js.map fun j =>
      orient (.append (prefixedZ m (j+1) 0) (prefixedZ (m-1) j 1)) (if r%4=1 then j-1 else j)
    have hp : available m (parts pairs) := parts_available _ _ (mapped_available m js _
      (by intro j _; simp [available,small]))
    have hpz : available m (parts (js.map (fun j => prefixedZ (m-2) j 2) ++
        [prefixedZ (m-1) ((m-2)/2) 1,(parts pairs).rev])) := by
      apply parts_available
      intro e he
      rcases List.mem_append.mp he with hin|hin
      · exact left e hin
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hin
        rcases hin with rfl|rfl
        · simp [small]
        · exact hp
    split <;> rename_i hpar
    · exact ⟨by simpa only [pairs,js,hpar,if_true] using hpz,small.1⟩
    · simpa only [pairs,js,hpar,if_false] using hpz
  split
  · constructor <;> apply parts_available <;> apply mapped_available <;>
      intro j _ <;> simp [available,small]
  split
  · constructor <;> apply parts_available <;> apply mapped_available <;>
      intro j _ <;> simp [available,small]
  · apply parts_available
    intro e he
    rcases List.mem_append.mp he with hb|hlast
    · rcases List.mem_append.mp hb with hhead|hbody
      · exact mapped_available m _ _ (by intro j _; simp [available,k₀]) _ hhead
      · exact mapped_available m _ _ (by intro j _; simp [available,k₀,k₁]) _ hbody
    · simp only [List.mem_singleton] at hlast; subst e; exact k₀

theorem zero_rules_use_earlier_widths (m : Nat) : available m (zeroRule m) := by
  simp only [zeroRule,Id.run,pure,Bind.bind]
  split
  · trivial
  split
  · exact ⟨trivial,trivial⟩
  rename_i h3
  have hm : 4≤m := by omega
  apply parts_available
  intro e he
  rcases List.mem_append.mp he with hleft|hdesc
  · rcases List.mem_append.mp hleft with hasc|hcenter
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hasc
      simp at hr
      exact delta_available _ _ hm (by omega) (by omega)
    · split at hcenter <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hcenter
      · rcases hcenter with rfl|rfl <;> trivial
      · subst e; trivial
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hdesc
    simp at hr
    exact delta_available _ _ hm (by omega) (by omega)

end OneGray
