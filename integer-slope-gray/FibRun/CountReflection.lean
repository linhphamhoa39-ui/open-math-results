import FibRun.CountDegreeTwo

namespace FibRun.RunCount

def readFrom : Option State → List Bool → Bool
  | none, _ => false
  | some s, w => accepts s (w++[false,false])

def degFrom (s : Option State) (w : List Bool) := (flips w).countP (readFrom s)

@[simp] theorem read_cons (s : State) (b : Bool) (w : List Bool) :
    readFrom (some s) (b::w) = readFrom (step s b) w := by
  cases h : step s b <;> simp [readFrom, accepts, h]

theorem deg_cons (s : State) (b : Bool) (w : List Bool) :
    degFrom (some s) (b::w) = degFrom (step s b) w + (if readFrom (step s (!b)) w then 1 else 0) := by
  simp [degFrom, flips, List.countP_map, Function.comp_def, List.countP_cons]

theorem index_lt (w : List Bool) : index w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> simp [index, Nat.pow_succ] <;> omega

@[simp] theorem low_bit (width low high i : ℕ) (h : i < width) :
    (pack width low high).testBit i = low.testBit i := by
  simp [pack, Nat.shiftLeft_eq 1 width, h, show ¬width≤i by omega]

@[simp] theorem high_bit (width low high i : ℕ) :
    (pack width low high).testBit (width+i) = high.testBit i := by
  simp [pack, Nat.shiftLeft_eq 1 width, show ¬width+i<width by omega]

private theorem hit1 (d : ℕ) (b : Bool) : (decide (1≤d) || b) = decide (1≤d+(if b then 1 else 0)) := by
  cases b <;> simp

private theorem hit2 (d : ℕ) (b : Bool) :
    (decide (2≤d) || (decide (1≤d) && b)) = decide (2≤d+(if b then 1 else 0)) := by
  cases b <;> simp; omega

private theorem hit3 (d : ℕ) (b : Bool) :
    (decide (3≤d) || (decide (2≤d) && b)) = decide (3≤d+(if b then 1 else 0)) := by
  cases b <;> simp; omega

structure Correct (t : Tables) (s : Option State) (w : List Bool) : Prop where
  vertices : t.vertices.testBit (index w) = readFrom s w
  one : t.one.testBit (index w) = decide (1 ≤ degFrom s w)
  two : t.two.testBit (index w) = decide (2 ≤ degFrom s w)
  three : t.three.testBit (index w) = decide (3 ≤ degFrom s w)

theorem correct (w : List Bool) (state : Option State) : Correct (table w.length state) state w := by
  induction w generalizing state with
  | nil =>
    cases state with
    | none => exact ⟨rfl,rfl,rfl,rfl⟩
    | some s =>
      constructor <;> simp [table, readFrom, degFrom, flips, index]; split <;> simp_all
  | cons b w ih =>
    cases state with
    | none =>
      have h : readFrom none = fun _ => false := rfl
      constructor <;> simp [table,empty,readFrom,degFrom,h]
    | some s =>
      have l := ih (step s false)
      have r := ih (step s true)
      cases b <;> constructor <;>
        simp only [List.length_cons,table,combine,index,low_bit _ _ _ _ (index_lt w),high_bit,
          Nat.testBit_or,Nat.testBit_and,l.vertices,r.vertices,l.one,r.one,l.two,r.two,l.three,r.three,
          read_cons,deg_cons,Bool.not_false,Bool.not_true,hit1,hit2,hit3]

theorem mask_spec (w : List Bool) : (degreeTwoMask w.length).testBit (index w) = true ↔
    valid w = true ∧ degree w = 2 := by
  obtain ⟨v,_,s,t⟩ := correct w (some .free)
  change _ ↔ readFrom (some .free) w = true ∧ degFrom (some .free) w = 2
  simp only [degreeTwoMask,Nat.testBit_and,Nat.testBit_xor,v,s,t,Bool.and_eq_true]
  generalize degFrom (some .free) w = d
  by_cases h : 2 ≤ d <;> by_cases j : 3 ≤ d <;> simp_all <;> omega

end FibRun.RunCount
