import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Chain
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace QUniform

abbrev Word := List Bool

inductive State where
  | o (capacity : ℕ)
  | z (zeros : ℕ)
  deriving DecidableEq, Repr

def onZero : State → State
  | .o _ => .z 1
  | .z a => .z (a+1)

def onOne (q : ℕ) : State → Option State
  | .o 0 => none
  | .o (c+1) => some (.o c)
  | .z a => if 2≤q*a then some (.o (q*a-2)) else none

def Allowed (q : ℕ) (s : State) : Word → Bool
  | [] => true
  | false::w => Allowed q (onZero s) w
  | true::w => match onOne q s with
    | none => false
    | some r => Allowed q r w

/-- Natural one-bit prefix decomposition, in lexicographic order. -/
def Words (q : ℕ) (s : State) : ℕ → List Word
  | 0 => [[]]
  | n+1 => (Words q (onZero s) n).map (false::·) ++
      match onOne q s with
      | none => []
      | some r => (Words q r n).map (true::·)

theorem words_mem (q : ℕ) (s : State) (n : ℕ) (w : Word) :
    w ∈ Words q s n ↔ w.length=n ∧ Allowed q s w=true := by
  induction n generalizing s w with
  | zero => cases w <;> simp [Words,Allowed]
  | succ n ih =>
    cases h : onOne q s with
    | none =>
      cases w with
      | nil => simp [Words,h]
      | cons a w => cases a <;> simp [Words,Allowed,h,List.mem_map,ih]
    | some r =>
      cases w with
      | nil => simp [Words,h]
      | cons a w => cases a <;> simp [Words,Allowed,h,List.mem_map,ih]

theorem words_nodup (q : ℕ) (s : State) (n : ℕ) : (Words q s n).Nodup := by
  induction n generalizing s with
  | zero => simp [Words]
  | succ n ih =>
    have mapped (b : Bool) (r : State) : ((Words q r n).map (b::·)).Nodup :=
      (ih r).map (fun _ _ h => (List.cons.inj h).2)
    cases h : onOne q s with
    | none => simpa [Words,h] using mapped false (onZero s)
    | some r =>
      simp only [Words,h,List.nodup_append]
      exact ⟨mapped _ _,mapped _ _,by simp [List.disjoint_iff_ne]⟩

/-- The sign of one binary word, positive on even Hamming weight. -/
def sign : Word → ℤ
  | [] => 1
  | false::w => sign w
  | true::w => -sign w

theorem sign_eq (w : Word) : sign w = (-1 : ℤ) ^ (w.count true) := by
  induction w with
  | nil => simp [sign]
  | cons b w ih => cases b <;> simp [sign, ih, pow_succ]

def balance (ws : List Word) : ℤ := (ws.map sign).sum

def imbalance (q : ℕ) (s : State) (n : ℕ) : ℤ := balance (Words q s n)

@[simp] theorem balance_append (xs ys : List Word) :
    balance (xs ++ ys)=balance xs + balance ys := by simp [balance]

@[simp] theorem balance_zero (xs : List Word) : balance (xs.map (false::·)) = balance xs := by
  induction xs <;> simp_all [balance,sign]

@[simp] theorem balance_one (xs : List Word) : balance (xs.map (true::·)) = -balance xs := by
  induction xs <;> simp_all [balance,sign,neg_add_rev,add_comm]

@[simp] theorem imbalance_zero (q : ℕ) (s : State) : imbalance q s 0=1 := by
  simp [imbalance,Words,balance,sign]

theorem imbalance_succ (q : ℕ) (s : State) (n : ℕ) :
    imbalance q s (n+1) = imbalance q (onZero s) n -
      ((onOne q s).map (fun r=>imbalance q r n)).getD 0 := by
  cases h : onOne q s <;> simp [imbalance,Words,h,sub_eq_add_neg]

end QUniform
