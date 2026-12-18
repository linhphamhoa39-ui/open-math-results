import QUniform.Tracks.Cover

namespace QUniform.Tracks

abbrev Port := Fin 16
abbrev Split := Bool × Port

/-- The four encoded bits are right-padded with zeros at larger widths. -/
def splitPort (c : Port) : Split :=
  (decide (8≤c.val),⟨2*c.val%16,by omega⟩)

def terminal : ℕ → Port → Word
  | 0,_ => []
  | n+1,c => (splitPort c).1 :: terminal n (splitPort c).2

def view (n : ℕ) (p : Split) : Word := p.1 :: terminal n p.2

def lift (b : Bool) (s : Signature Port) : Signature Split :=
  s.map (Prod.map (b,·) (b,·))

def liftParent (s : Signature Port) : Signature Split :=
  s.map (Prod.map splitPort splitPort)

def crosses (p q : Split) : Bool := (p.1 != q.1) && (p.2 == q.2)

theorem crosses_sound {a b} (h : crosses a b = true) (n : ℕ) : Edge (view n a) (view n b) := by
  obtain ⟨x,u⟩ := a
  obtain ⟨y,v⟩ := b
  cases x <;> cases y <;> simp_all [crosses,view,Edge,oneBit]

/-- Edit the leading components of a path cover. Opcode zero reverses the first
component, one exchanges two adjacent components, and two joins them at a bit flip. -/
def front : ℕ → Signature Split → Option (Signature Split)
  | 0,(a,b)::xs => some ((b,a)::xs)
  | 1,x::y::xs => some (y::x::xs)
  | 2,(a,b)::(c,d)::xs => if crosses b c then some ((a,d)::xs) else none
  | _,_ => none

theorem front_sound {n s xs d t} (h : Cover (view n) s xs) (e : front d s=some t) :
    Cover (view n) t xs := by
  match d,s with
  | 0, (a,b)::s =>
    simp [front] at e; subst t
    cases h with
    | cons p h perm => exact .cons p.rev h (((List.reverse_perm _).append_right _).trans perm)
  | 1, x::y::s =>
    simp [front] at e; subst t
    cases h with
    | cons p h hp =>
      cases h with
      | cons r h hr =>
        apply Cover.cons r (.cons p h (.refl _))
        apply List.Perm.trans _ hp
        apply List.Perm.trans _ (hr.append_left _)
        simpa [List.append_assoc] using (List.perm_append_comm.append_right _)
  | 2, (a,b)::(c,d)::s =>
    simp only [front] at e
    split at e
    next g =>
      simp at e; subst t
      cases h with
      | cons p h hp =>
        cases h with
        | cons r h hr =>
          exact .cons (p.cat r (crosses_sound g n)) h
            (by simpa [List.append_assoc] using (hr.append_left _).trans hp)
    next => contradiction
  | 0, [] => contradiction
  | 1, [] => contradiction
  | 1, [_] => contradiction
  | 2, [] => contradiction
  | 2, [_] => contradiction
  | _+3, _ => contradiction

def edit (d : ℕ) : ℕ → Signature Split → Option (Signature Split)
  | 0,s => front d s
  | i+1,x::s => (edit d i s).map (x::·)
  | _+1,[] => none

theorem edit_sound {n s xs d i t} (h : Cover (view n) s xs) (e : edit d i s=some t) :
    Cover (view n) t xs := by
  induction i generalizing s xs t with
  | zero => exact front_sound h e
  | succ i ih =>
    cases h with
    | nil => contradiction
    | cons p h perm =>
      simp [edit] at e
      obtain ⟨_,g,rfl⟩ := e
      exact .cons p (ih h g) perm

def run : List ℕ → Signature Split → Option (Signature Split)
  | [],s => some s
  | op::ops,s => (edit (op%3) (op/3) s).bind (run ops)

theorem run_sound {n s xs ops t} (h : Cover (view n) s xs) (e : run ops s=some t) :
    Cover (view n) t xs := by
  induction ops generalizing s with
  | nil => simp [run] at e; subst t; exact h
  | cons op ops ih =>
    simp only [run] at e
    cases g : edit (op%3) (op/3) s with
    | none => simp [g] at e
    | some v => exact ih (edit_sound h g) (by simpa [g] using e)

/-- A finite checked routing expands to vertex-disjoint covering paths. -/
theorem route {n A B C xs ys ops}
    (h : Cover (terminal n) A xs) (j : Cover (terminal n) B ys)
    (e : run ops (lift false A ++ lift true B)=some (liftParent C)) :
    Cover (terminal (n+1)) C (xs.map (false::·)++ys.map (true::·)) := by
  have a : Cover (view n) (lift false A) (xs.map (false::·)) :=
    h.pref _ _ (fun _=>rfl)
  have b : Cover (view n) (lift true B) (ys.map (true::·)) :=
    j.pref _ _ (fun _=>rfl)
  exact Cover.of_changeLabels splitPort (fun _=>rfl) (run_sound (a.append b) e)

end QUniform.Tracks
