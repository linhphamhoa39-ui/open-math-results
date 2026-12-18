import QUniform.Basic
import Mathlib.Data.Nat.ModEq

namespace QUniform.Tracks

inductive Form where
  | o (c h : ℕ)
  | z (a d : ℕ)
  | f (n : ℕ)
  deriving DecidableEq, Repr

def width (q : ℕ) : Form → ℕ
  | .o c h => c+h
  | .z a d => q*a+d
  | .f n => n

def Good : Form → Prop
  | .z a _ => 0<a
  | _ => True

def left (q : ℕ) : Form → Form
  | .o c h => if q<c+h then .z 1 (c+h-1-q) else .f (c+h-1)
  | .z a d => if q+1≤d then .z (a+1) (d-q-1) else .f (q*a+d-1)
  | .f n => .f (n-1)

def right (q : ℕ) : Form → Option Form
  | .o c h => if 0<c then some (.o (c-1) h) else none
  | .z a d => some (.o (q*a-2) (d+1))
  | .f n => some (.o (n-1) 0)

def list (q : ℕ) (s : Form) : List Word :=
  match s with
  | .o c h => Words q (.o c) (c+h)
  | .z a d => Words q (.z a) (q*a+d)
  | .f n => Words q (.z (n+1)) n

def rank (t p v : ℕ) := if v<t then v else t+(v-t)%p

def reduce (t p : ℕ) : Form → Form
  | .o c h => .o (rank t p c) (rank t p h)
  | .z a d => .z (rank t p a) (rank t p d)
  | .f n => .f (rank t p n)

def thr (q : ℕ) := if q=3 then 10 else 24
def per (q : ℕ) := if q=3 then 10 else 6
def bound (q : ℕ) := thr q+q+2
def top (q : ℕ) := bound q+per q-1
def repr (q : ℕ) := reduce (bound q) (per q)
def key (q : ℕ) := reduce (thr q) (per q)

def inBox (q : ℕ) : Form → Prop
  | .f n => n≤top q
  | .o c h | .z c h => c≤top q ∧ h≤top q

structure Representative (q : ℕ) (s : Form) : Prop where
  good : Good (repr q s)
  pos : 0<width q (repr q s)
  bounded : inBox q (repr q s)
  selfKey : key q s=key q (repr q s)
  leftKey : key q (left q s)=key q (left q (repr q s))
  rightKey : (right q s).map (key q)=(right q (repr q s)).map (key q)
  minWidth : min (width q s) 5=min (width q (repr q s)) 5

theorem left_good (q : ℕ) (s : Form) : Good (left q s) := by
  cases s with
  | o c h => simp only [left]; split <;> simp [Good]
  | z a d => simp only [left]; split <;> simp [Good]
  | f n => trivial

theorem right_good (q : ℕ) (s t : Form) (hr : right q s=some t) : Good t := by
  cases s <;> simp only [right] at hr
  · split at hr <;> cases hr
    trivial
  all_goals cases hr; trivial

theorem left_width (q : ℕ) (s : Form) : width q (left q s) = width q s-1 := by
  cases s with
  | o c h =>
    simp only [left]
    split <;> simp [width]
    all_goals omega
  | z a d =>
    simp only [left]
    split <;> simp [width,Nat.mul_add]
    all_goals omega
  | f n => rfl

theorem right_width (q : ℕ) (hq : 2≤q) (s t : Form) (hs : Good s)
    (hr : right q s=some t) : width q t = width q s-1 := by
  cases s with
  | o c h =>
    simp only [right] at hr
    split at hr <;> cases hr
    simp only [width]
    omega
  | z a d =>
    change 0<a at hs
    have hc : 2≤q*a := le_trans hq (Nat.le_mul_of_pos_right _ hs)
    cases hr
    simp only [width]
    omega
  | f n => cases hr; simp [width]

private theorem osame (q n c d : ℕ) (hc : n≤c) (hd : n≤d) :
    Words q (.o c) n=Words q (.o d) n := by
  induction n generalizing c d with
  | zero => rfl
  | succ n ih =>
    cases c with
    | zero => omega
    | succ c =>
      cases d with
      | zero => omega
      | succ d => simp [Words,onZero,onOne,ih c d (by omega) (by omega)]

private theorem zsame (q : ℕ) (hq : 2≤q) (n a b : ℕ) (ha : n<q*a) (hb : n<q*b) :
    Words q (.z a) n=Words q (.z b) n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    have eqz := ih (a+1) (b+1) (by simp [Nat.mul_add]; omega) (by simp [Nat.mul_add]; omega)
    have eqo := osame q n (q*a-2) (q*b-2) (by omega) (by omega)
    simp [Words,onZero,onOne,show 2≤q*a by omega,show 2≤q*b by omega,eqz,eqo]

private theorem free_gt (q : ℕ) (hq : 2≤q) (n : ℕ) : n<q*(n+1) :=
  lt_of_lt_of_le (by omega : n<n+1) (Nat.le_mul_of_pos_left _ (by omega))

theorem list_succ (q : ℕ) (hq : 2≤q) (s : Form) (hs : Good s) (hn : 0<width q s) :
    list q s = (list q (left q s)).map (false::·) ++
      (right q s).toList.flatMap (fun t=>(list q t).map (true::·)) := by
  cases s with
  | o c h =>
    change 0<c+h at hn
    have step : c+h=(c+h-1)+1 := by omega
    have left_eq : list q (left q (.o c h)) = Words q (.z 1) (c+h-1) := by
      simp only [left]
      split
      · simp only [list,Nat.mul_one]
        congr 1
        omega
      · exact zsame q hq _ _ _ (free_gt q hq _) (by simp; omega)
    rw [left_eq]
    change Words q (.o c) (c+h)=_
    conv_lhs => rw [step,Words]
    cases c with
    | zero => simp [onZero,onOne,right]
    | succ c =>
      simp only [onZero,onOne,right,show 0<c+1 by omega,if_true,Option.toList_some,
        List.flatMap_singleton,list,Nat.succ_sub_one]
      rw [show c+1+h-1=c+h by omega]
  | z a d =>
    change 0<a at hs
    change 0<q*a+d at hn
    have hqa : 2≤q*a := le_trans hq (Nat.le_mul_of_pos_right _ hs)
    have step : q*a+d=(q*a+d-1)+1 := by omega
    have left_eq : list q (left q (.z a d)) = Words q (.z (a+1)) (q*a+d-1) := by
      simp only [left]
      split
      · simp only [list,Nat.mul_add,Nat.mul_one]
        congr 1
        omega
      · exact zsame q hq _ _ _ (free_gt q hq _) (by simp [Nat.mul_add]; omega)
    rw [left_eq]
    change Words q (.z a) (q*a+d)=_
    conv_lhs => rw [step,Words]
    simp only [onZero,onOne,if_pos hqa,right,Option.toList_some,List.flatMap_singleton,list]
    rw [show q*a-2+(d+1)=q*a+d-1 by omega]
  | f n =>
    change 0<n at hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    have h1 := free_gt q hq (k+1)
    have h2 : k<q*(k+1+1+1) := by
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have e := zsame q hq k (k+1+1+1) (k+1) h2 (free_gt q hq k)
    have a := osame q k (q*(k+1+1)-2) k (by omega) (by omega)
    simp [list,left,right,Words,onZero,onOne,show 2≤q*(k+1+1) by omega,e,a]

/-- Agreement up to a threshold, with congruent high coordinates. -/
private def Rel (t p x y : ℕ) : Prop :=
  Nat.ModEq p x y ∧ (x=y ∨ t≤x ∧ t≤y)

private theorem rel_rank (b p v : ℕ) : Rel b p v (rank b p v) := by
  by_cases h : v<b
  · simp [Rel,rank,h,Nat.ModEq]
  · simp only [rank,if_neg h]
    refine ⟨?_,Or.inr ⟨by omega,by omega⟩⟩
    have eqn : b+(v-b)=v := by omega
    rw [←eqn] at ⊢
    simp only [Nat.add_sub_cancel_left]
    exact (Nat.mod_modEq (v-b) p).symm.add_left b

private theorem rel_low {t b p x y : ℕ} (h : Rel b p x y) (hb : t≤b) : Rel t p x y :=
  ⟨h.1,h.2.imp id (fun z=>⟨hb.trans z.1,hb.trans z.2⟩)⟩

private theorem rel_const (t p x : ℕ) : Rel t p x x := ⟨.refl _,Or.inl rfl⟩

private theorem rel_plus {t p a b c d : ℕ} (h : Rel t p a b) (g : Rel t p c d) :
    Rel t p (a+c) (b+d) := by
  refine ⟨h.1.add g.1,?_⟩
  rcases h.2 with rfl|⟨_,_⟩ <;> rcases g.2 with rfl|⟨_,_⟩ <;> omega

private theorem rel_mul {t p a b : ℕ} (h : Rel t p a b) (q : ℕ) (hq : 0<q) :
    Rel t p (q*a) (q*b) := by
  refine ⟨h.1.mul_left _,?_⟩
  rcases h.2 with rfl|⟨ha,hb⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨ha.trans (Nat.le_mul_of_pos_left _ hq),hb.trans (Nat.le_mul_of_pos_left _ hq)⟩

private theorem rel_minus {t p b a a' : ℕ} (h : Rel b p a a') (d : ℕ) (hd : t+d≤b) :
    Rel t p (a-d) (a'-d) := by
  rcases h.2 with rfl|⟨ha,hb⟩
  · exact rel_const ..
  · refine ⟨Nat.ModEq.add_right_cancel' d ?_,Or.inr ⟨by omega,by omega⟩⟩
    simpa only [Nat.sub_add_cancel (by omega : d≤a),Nat.sub_add_cancel (by omega : d≤a')] using h.1

private theorem rel_key {t p a b : ℕ} (h : Rel t p a b) : rank t p a=rank t p b := by
  rcases h.2 with rfl|⟨ha,hb⟩
  · rfl
  · simp only [rank,if_neg (by omega : ¬a<t),if_neg (by omega : ¬b<t)]
    exact congrArg (t+·) (rel_minus h t (t:=0) (by omega)).1

private theorem rel_le {t p a b : ℕ} (h : Rel t p a b) (d : ℕ) (hd : d≤t) :
    d≤a ↔ d≤b := by rcases h.2 with rfl|⟨_,_⟩ <;> omega

private theorem rel_min {t p a b : ℕ} (h : Rel t p a b) (d : ℕ) (hd : d≤t) :
    min a d=min b d := by rcases h.2 with rfl|⟨_,_⟩ <;> omega

private theorem rank_bound (b p v : ℕ) (hp : 0<p) : rank b p v ≤ b+p-1 := by
  unfold rank
  split <;> have := Nat.mod_lt (v-b) hp <;> omega

theorem representative (q : ℕ) (hq : q=3 ∨ q=4) (s : Form) (hs : Good s)
    (hn : 0<width q s) : Representative q s := by
  let B := bound q
  let T := thr q
  let P := per q
  let cut := rank B P
  have hb : B=T+q+2 := rfl
  have ht : 5≤T := by dsimp [T,thr]; split <;> decide
  have hp : 0<P := by dsimp [P,per]; split <;> decide
  have hqpos : 0<q := by omega
  have rr (x : ℕ) : Rel B P x (cut x) := rel_rank B P x
  have kr {x y : ℕ} (h : Rel B P x y) : rank T P x=rank T P y :=
    rel_key (rel_low h (by omega))
  have minus {x y : ℕ} (h : Rel B P x y) (k : ℕ) (hk : k≤q+2) :
      rank T P (x-k)=rank T P (y-k) := rel_key (rel_minus h k (by omega))
  have small (x : ℕ) : cut x ≤ top q := rank_bound B P x hp
  cases s with
  | f n =>
    change 0<n at hn
    have h := rr n
    refine ⟨trivial,(rel_le h 1 (by omega)).mp hn,small n,?_,?_,?_,rel_min h 5 (by omega)⟩
    · exact congrArg Form.f (kr h)
    · exact congrArg Form.f (minus h 1 (by omega))
    · exact congrArg (fun v=>some (Form.o v (rank T P 0))) (minus h 1 (by omega))
  | o c h =>
    change 0<c+h at hn
    have a := rr c
    have b := rr h
    have n := rel_plus a b
    refine ⟨trivial,(rel_le n 1 (by omega)).mp hn,⟨small c,small h⟩,?_,?_,?_,rel_min n 5 (by omega)⟩
    · exact congrArg₂ Form.o (kr a) (kr b)
    · change key q (if q<c+h then .z 1 (c+h-1-q) else .f (c+h-1)) =
        key q (if q<cut c+cut h then .z 1 (cut c+cut h-1-q) else .f (cut c+cut h-1))
      have eqn := rel_le n (q+1) (by omega)
      by_cases he : q<c+h
      · rw [if_pos he,if_pos (by omega : q<cut c+cut h)]
        apply congrArg (Form.z (rank T P 1))
        simpa only [Nat.sub_sub,Nat.add_comm 1 q] using minus n (q+1) (by omega)
      · rw [if_neg he,if_neg (by omega : ¬q<cut c+cut h)]
        exact congrArg Form.f (minus n 1 (by omega))
    · change (if 0<c then some (.o (c-1) h) else none).map (key q) =
        (if 0<cut c then some (.o (cut c-1) (cut h)) else none).map (key q)
      have eqn := rel_le a 1 (by omega)
      by_cases he : 0<c
      · rw [if_pos he,if_pos (by omega : 0<cut c)]
        exact congrArg some (congrArg₂ Form.o (minus a 1 (by omega)) (kr b))
      · rw [if_neg he,if_neg (by omega : ¬0<cut c)]
  | z a d =>
    change 0<a at hs
    change 0<q*a+d at hn
    have x := rr a
    have y := rr d
    have z := rel_mul x q hqpos
    have n := rel_plus z y
    refine ⟨(rel_le x 1 (by omega)).mp hs,(rel_le n 1 (by omega)).mp hn,
      ⟨small a,small d⟩,?_,?_,?_,rel_min n 5 (by omega)⟩
    · exact congrArg₂ Form.z (kr x) (kr y)
    · change key q (if q+1≤d then .z (a+1) (d-q-1) else .f (q*a+d-1)) =
        key q (if q+1≤cut d then .z (cut a+1) (cut d-q-1) else .f (q*cut a+cut d-1))
      have eqn := rel_le y (q+1) (by omega)
      by_cases he : q+1≤d
      · rw [if_pos he,if_pos (eqn.mp he)]
        apply congrArg₂ Form.z (kr (rel_plus x (rel_const B P 1)))
        simpa only [Nat.sub_sub] using minus y (q+1) (by omega)
      · rw [if_neg he,if_neg (by omega : ¬q+1≤cut d)]
        exact congrArg Form.f (minus n 1 (by omega))
    · exact congrArg some (congrArg₂ Form.o (minus z 2 (by omega)) (kr (rel_plus y (rel_const B P 1))))

end QUniform.Tracks
