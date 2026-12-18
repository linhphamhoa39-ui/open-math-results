import FibRun.IrregularClass
import FibRun.IrregularMark
import FibRun.IrregularEncoding
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Vector.Basic

namespace FibRun.IrregularSeries
open IrregularDegree
noncomputable section

def natG := Gr.line 1 (by decide)
def evenG := Gr.line 2 (by decide)

def Gr.shift {α} (k : ℕ) (a : Gr α) : Gr α :=
  ((Gr.atom k).prod a).transport
    {toFun:=fun x => ((),x),invFun:=Prod.snd,left_inv:=fun _ => rfl,right_inv:=fun _ => rfl}

theorem Gr.series_shift {α} (k : ℕ) (a : Gr α) :
    (a.shift k).series=PowerSeries.X^k*a.series := by
  simp [Gr.shift,Gr.series_transport,Gr.series_prod,Gr.series_atom]

@[simp] theorem Gr.shift_w {α} (k : ℕ) (a : Gr α) (x : α) : (a.shift k).w x=k+a.w x := rfl

def coreG := evenG.shift 3
def runG : Gr Run := coreG.prod natG

theorem body_length (rs : List Run) : (body rs).length=blocks rs := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k,e⟩ := x
    simp [body,blocks,ih]; omega

def listG : Gr (List Run) where
  w := blocks
  fin n := by
    letI : Finite (List.Vector Bool n) := Finite.of_equiv (Fin n → Bool) (Equiv.vectorEquivFin _ _).symm
    let encode (y : {xs : List Run // blocks xs=n}) : List.Vector Bool n :=
      ⟨body y.val, (body_length y.val).trans y.2⟩
    apply Finite.of_injective (fun y => (Equiv.vectorEquivFin Bool n) (encode y))
    intro a b he
    have hh : body a.val=body b.val := congrArg (fun y : List.Vector Bool n => y.val) ((Equiv.vectorEquivFin Bool n).injective he)
    exact Subtype.ext (label_injective (show label 0 a.val=label 0 b.val from hh)).2

theorem listG_spec : listG.series = 1+coreG.series*natG.series*listG.series := by
  let rhs := (Gr.atom 0).sum (runG.prod listG)
  let split : List Run ≃ (Unit ⊕ (Run × List Run)) :=
    {toFun:=fun xs => match xs with | [] => .inl () | a::as => .inr (a,as),
     invFun:=fun q => match q with | .inl _ => [] | .inr (a,as) => a::as,
     left_inv:=by intro x; cases x <;> rfl,
     right_inv:=by intro x; rcases x with _|⟨_,_⟩ <;> rfl}
  have hi := Gr.iso listG rhs split (by
    intro xs; cases xs with
    | nil => rfl
    | cons a as =>
      obtain ⟨k,e⟩ := a
      change (3+2*k+1*e)+blocks as=2*k+3+e+blocks as
      omega)
  simpa [rhs,Gr.series_sum,Gr.series_prod,Gr.series_atom,runG] using hi

theorem natG_spec : (1-PowerSeries.X)*natG.series=1 := by
  have h := Gr.geom 1 (by decide)
  change natG.series=1+PowerSeries.X^1*natG.series at h
  rw [pow_one] at h
  linear_combination h

theorem evenG_spec : (1-PowerSeries.X^2)*evenG.series=1 := by
  have h := Gr.geom 2 (by decide)
  change evenG.series=1+PowerSeries.X^2*evenG.series at h
  linear_combination h

theorem coreG_spec : coreG.series=PowerSeries.X^3*evenG.series := Gr.series_shift _ _

/-- Extract the last free gap while assigning each earlier free gap to the
following core. This preserves weight and works for an empty list of runs. -/
def detach : ℕ → List Run → List Run × ℕ
  | p,[] => ([],p)
  | p,(k,e)::xs => let r:=detach e xs; ((k,p)::r.1,r.2)

def stitch : List Run → ℕ → ℕ × List Run
  | [],f => (f,[])
  | (k,p)::xs,f => let r:=stitch xs f; (p,(k,r.1)::r.2)

theorem stitch_detach (p : ℕ) (xs : List Run) :
    stitch (detach p xs).1 (detach p xs).2=(p,xs) := by
  induction xs generalizing p with
  | nil => rfl
  | cons r xs ih => obtain ⟨k,e⟩ := r; simp [detach,stitch,ih]

theorem detach_stitch (xs : List Run) (p : ℕ) :
    detach (stitch xs p).1 (stitch xs p).2=(xs,p) := by
  induction xs generalizing p with
  | nil => rfl
  | cons r xs ih => obtain ⟨k,e⟩ := r; simp [detach,stitch,ih]

theorem stitch_weight (xs : List Run) (p : ℕ) :
    (stitch xs p).1+blocks (stitch xs p).2=blocks xs+p := by
  induction xs generalizing p with
  | nil => simp [stitch,blocks]
  | cons r xs ih => obtain ⟨k,e⟩ := r; have := ih p; simp [stitch,blocks]; omega

theorem stitch_gap (xs : List Run) (p : ℕ) :
    lastGap (stitch xs p).1 (stitch xs p).2=p := by
  induction xs with
  | nil => rfl
  | cons r xs ih => obtain ⟨k,e⟩ := r; exact ih

end
end FibRun.IrregularSeries
