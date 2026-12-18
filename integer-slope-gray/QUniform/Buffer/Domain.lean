import QUniform.Basic

namespace QUniform.Buffer

def Good : State → Prop | .o _ => True | .z a => 0<a

def kind : State → ℕ
  | .o c => min c 5
  | .z 1 => 6
  | .z _ => 7

structure Rule where
  parent : ℕ
  left : ℕ
  right : Option ℕ
  deriving DecidableEq, Repr

def rules : List Rule := [
  ⟨0,6,none⟩,⟨1,6,some 0⟩,⟨2,6,some 1⟩,⟨3,6,some 2⟩,⟨4,6,some 3⟩,
  ⟨5,6,some 4⟩,⟨5,6,some 5⟩,
  ⟨6,7,some 3⟩,⟨6,7,some 4⟩,⟨6,7,some 5⟩,⟨7,7,some 5⟩]

def ruleOf (q : ℕ) (s : State) : Rule :=
  ⟨kind s, kind (onZero s), (onOne q s).map kind⟩

/-- Fixed-width big-endian binary digits. -/
def bits : ℕ → ℕ → Word
  | 0,_ => []
  | d+1,x => bits d (x/2) ++ [decide (x%2=1)]

private def cap4 (t x : ℕ) : Bool := decide (4≤t ∨ x < 16 - 2^(3-t))

def K (t : ℕ) : List ℕ := (List.range 16).filter
  (fun x => cap4 t x && decide (t≠3 ∨ x%4≠3))

/-- Legal four-bit words outside the reserved set. -/
def baseX (t : ℕ) : List ℕ := (List.range 16).filter
  (fun x => cap4 t x && decide (x∉K t))

def X (r : Rule) : List ℕ :=
  (K r.left ++ (r.right.toList.flatMap (fun t=>(K t).map (16+·)))).filter
    (fun x=>decide (x∉(K r.parent).map (2*·)))

def insideKind (t h : ℕ) : List Word :=
  (K t).map (fun x=>bits 4 x ++ List.replicate h false)

def inside (_q : ℕ) (s : State) (h : ℕ) : List Word := insideKind (kind s) h

def outside (q : ℕ) (s : State) : ℕ → List Word
  | 0 => (baseX (kind s)).map (bits 4)
  | h+1 =>
    (X (ruleOf q s)).map (fun x=>bits 5 x ++ List.replicate h false) ++
    (outside q (onZero s) h).map (false::·) ++
    match onOne q s with
    | none => []
    | some r => (outside q r h).map (true::·)

theorem outside_zero (q : ℕ) (s : State) : outside q s 0=(baseX (kind s)).map (bits 4) := rfl

theorem outside_succ (q : ℕ) (s : State) (h : ℕ) :
    outside q s (h+1) =
    (X (ruleOf q s)).map (fun x=>bits 5 x ++ List.replicate h false) ++
    (outside q (onZero s) h).map (false::·) ++
    match onOne q s with
    | none => []
    | some r => (outside q r h).map (true::·) := rfl

theorem ruleOf_mem (q : ℕ) (hq : 5≤q) (s : State) (hs : Good s) :
    ruleOf q s ∈ rules := by
  cases s with
  | o c =>
    match c with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp [ruleOf,rules,onZero,onOne,kind]
    | c+6 =>
      simp [ruleOf,rules,onZero,onOne,kind,Nat.min_eq_right (by omega : 5≤c+6),
        Nat.min_eq_right (by omega : 5≤c+5)]
  | z a =>
    match a with
    | 0 => contradiction
    | 1 =>
      have ok : 2≤q := by omega
      simp [ruleOf,rules,onZero,onOne,kind,ok]
      omega
    | a+2 =>
      have h : 7≤q*(a+2) := le_trans (by decide : 7≤5*2) (Nat.mul_le_mul hq (by omega))
      simp [ruleOf,rules,onZero,onOne,kind,show 2≤q*(a+2) by omega,
        Nat.min_eq_right (by omega : 5≤q*(a+2)-2)]

theorem good_zero (s : State) : Good (onZero s) := by cases s <;> simp [onZero,Good]

theorem good_one (q : ℕ) (s t : State) (h : onOne q s=some t) : Good t := by
  cases s with
  | o c =>
    cases c <;> simp [onOne] at h
    subst t
    trivial
  | z a =>
    simp only [onOne] at h
    split at h <;> simp at h
    subst t
    trivial

private def full : ℕ → List Word
  | 0 => [[]]
  | n+1 => (full n).map (false::·) ++ (full n).map (true::·)

private theorem short_full (q : ℕ) (hq : 5≤q) (n : ℕ) (hn : n≤4) :
    (∀ a, 0<a → Words q (.z a) n = full n) ∧
    (∀ c, n≤c → Words q (.o c) n = full n) := by
  induction n with
  | zero => exact ⟨fun _ _=>rfl,fun _ _=>rfl⟩
  | succ n ih =>
    obtain ⟨hz,ho⟩ := ih (by omega)
    constructor
    · intro a ha
      have h : 5≤q*a := le_trans hq (Nat.le_mul_of_pos_right _ ha)
      simp [Words,full,onZero,onOne,show 2≤q*a by omega,hz,ho _ (by omega : n≤q*a-2)]
    · intro c hc
      cases c with
      | zero => omega
      | succ c =>
        simp [Words,full,onZero,onOne,hz,ho _ (by omega : n≤c)]

theorem short_same (q : ℕ) (hq : 5≤q) (n : ℕ) (hn : n≤4) (c : ℕ) :
    Words q (.o c) n = Words 5 (.o c) n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have h : n≤4 := by omega
    cases c <;> simp [Words,onZero,onOne,(short_full q hq n h).1 1 (by decide),
      (short_full 5 (by decide) n h).1 1 (by decide),ih h]

private theorem at_four (q : ℕ) (hq : 5≤q) (s : State) (hs : Good s) :
    Words q s 4 = Words 5 (.o (kind s)) 4 := by
  cases s with
  | o c =>
    by_cases h : c≤5
    · simpa [kind,Nat.min_eq_left h] using short_same q hq 4 (by decide) c
    · simp [kind,Nat.min_eq_right (by omega : 5≤c),(short_full q hq 4 (by decide)).2 c (by omega),
        (short_full 5 (by decide) 4 (by decide)).2 5 (by decide)]
  | z a =>
    change 0<a at hs
    rw [(short_full q hq 4 (by decide)).1 a hs]
    symm
    apply (short_full 5 (by decide) 4 (by decide)).2
    cases a with
    | zero => omega
    | succ a => cases a <;> simp [kind]

private theorem at_four_perm : ∀ t : Fin 8,
    (Words 5 (.o t.val) 4).Perm (insideKind t.val 0 ++ (baseX t.val).map (bits 4)) := by decide

private theorem kind_lt (s : State) : kind s<8 := by
  cases s with
  | o c => simp [kind]; omega
  | z a => cases a with | zero => decide | succ a => cases a <;> simp [kind]

private def childInside (r : Rule) (h : ℕ) : List Word :=
  (insideKind r.left h).map (false::·) ++ match r.right with
      | none => []
      | some t => (insideKind t h).map (true::·)

private def exposed (r : Rule) (h : ℕ) : List Word :=
  (X r).map (fun x=>bits 5 x ++ List.replicate h false)

private theorem exposed_base (r : Rule) (hr : r∈rules) :
    (childInside r 0).Perm (insideKind r.parent 1 ++ exposed r 0) := by
  have allRules : rules.all (fun t=>decide
      ((childInside t 0).Perm (insideKind t.parent 1 ++ exposed t 0)))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp allRules r hr)

private theorem exposed_perm (r : Rule) (hr : r∈rules) (h : ℕ) :
    (childInside r h).Perm (insideKind r.parent (h+1) ++ exposed r h) := by
  have p := (exposed_base r hr).map (fun w => w ++ List.replicate h false)
  cases r with
  | mk parent left right =>
    cases right <;>
      simpa [childInside,exposed,insideKind,List.map_append,List.map_map,Function.comp_def,
        List.append_assoc,List.replicate_succ] using p

private theorem rearrange (a b c d : List Word) :
    ((a++b)++(c++d)).Perm ((a++c)++(b++d)) := by
  simpa only [List.append_assoc] using (List.perm_append_comm_assoc b c d).append_left a

theorem words_perm (q : ℕ) (hq : 5≤q) (s : State) (hs : Good s) (h : ℕ) :
    (Words q s (4+h)).Perm (inside q s h ++ outside q s h) := by
  induction h generalizing s with
  | zero =>
    rw [Nat.add_zero,at_four q hq s hs]
    exact at_four_perm ⟨kind s,kind_lt s⟩
  | succ h ih =>
    have hl := (ih (onZero s) (good_zero s)).map (false::·)
    simp only [List.map_append] at hl
    have core := exposed_perm (ruleOf q s) (ruleOf_mem q hq s hs) h
    rw [show 4+(h+1)=(4+h)+1 by omega,Words,outside_succ]
    cases hr : onOne q s with
    | none =>
      simp only [hr,List.append_nil]
      have eqn : ((inside q (onZero s) h).map (false::·)).Perm
          (inside q s (h+1) ++ exposed (ruleOf q s) h) := by
        simpa [childInside,ruleOf,hr,inside] using core
      exact (hl.trans (eqn.append_right _)).trans (by simp [exposed,List.append_assoc])
    | some r =>
      simp only [hr]
      have hi := (ih r (good_one q s r hr)).map (true::·)
      simp only [List.map_append] at hi
      have eqn : ((inside q (onZero s) h).map (false::·) ++
          (inside q r h).map (true::·)).Perm (inside q s (h+1) ++ exposed (ruleOf q s) h) := by
        simpa [childInside,ruleOf,hr,inside] using core
      exact ((hl.append hi).trans (rearrange _ _ _ _)).trans
        ((eqn.append_right _).trans (by simp [exposed,List.append_assoc]))

end QUniform.Buffer
