import FibRun.IrregularWeights
import Mathlib.Tactic.FinCases

namespace FibRun.IrregularSeries
open IrregularDegree
noncomputable section

def GapT : Fin 3 → Type | 0 => Unit | 1 => Unit | 2 => ℕ
def GapG : (i : Fin 3) → Gr (GapT i) | 0 => Gr.atom 0 | 1 => Gr.atom 1 | 2 => natG.shift 2
def readGap : (i : Fin 3) → GapT i → ℕ | 0, _ => 0 | 1, _ => 1 | 2, n => (show ℕ from n)+2
def splitGap : ℕ → Σ i,GapT i | 0 => ⟨0,()⟩ | 1 => ⟨1,()⟩ | n+2 => ⟨2,n⟩

def gapEquiv : (Σ i,GapT i) ≃ ℕ where
  toFun x := readGap x.1 x.2
  invFun := splitGap
  left_inv x := by obtain ⟨i,v⟩ := x; fin_cases i <;> rfl
  right_inv n := by cases n with | zero => rfl | succ n => cases n <;> rfl

theorem gap_weight (i : Fin 3) (v : GapT i) : (GapG i).w v=readGap i v := by
  fin_cases i <;> simp [GapG,readGap,Gr.atom,natG,Gr.line,Nat.add_comm]

def TagT : Fin 5 → Type | 0 => Unit | 1 => Unit | 2 => Unit | 3 => ℕ | 4 => ℕ
def TagG : (i : Fin 5) → Gr (TagT i)
  | 0 => Gr.atom 1 | 1 => Gr.atom 3 | 2 => Gr.atom 3 | 3 => evenG.shift 5 | 4 => evenG.shift 5
def readTag : (i : Fin 5) → TagT i → Tag
  | 0,_ => .single | 1,_ => .first 0 | 2,_ => .last 0 | 3,n => .first ((show ℕ from n)+1) | 4,n => .last ((show ℕ from n)+1)
def splitTag : Tag → Σ i,TagT i
  | .single => ⟨0,()⟩ | .first 0 => ⟨1,()⟩ | .last 0 => ⟨2,()⟩
  | .first (n+1) => ⟨3,n⟩ | .last (n+1) => ⟨4,n⟩

def tagEquiv : (Σ i,TagT i) ≃ Tag where
  toFun x := readTag x.1 x.2
  invFun := splitTag
  left_inv x := by obtain ⟨i,v⟩ := x; fin_cases i <;> rfl
  right_inv t := by cases t with | single => rfl | first k | last k => cases k <;> rfl

theorem tag_weight (i : Fin 5) (v : TagT i) : (TagG i).w v=(readTag i v).core := by
  fin_cases i <;> simp [TagG,readTag,Tag.core,Gr.atom,evenG,Gr.line] <;> omega

def LeftT : Fin 3 → Type
  | 0 => Unit | 1 => List Run × ℕ | 2 => (List Run × ℕ) × ℕ
def LeftG : (i : Fin 3) → Gr (LeftT i)
  | 0 => Gr.atom 0 | 1 => listG.prod coreG | 2 => (listG.prod coreG).prod (natG.shift 1)
def readLeft : (i : Fin 3) → LeftT i → Left
  | 0,_ => .initial
  | 1,(xs,k) => .later (stitch xs 0).1 (stitch xs 0).2 k
  | 2,((xs,k),f) => .later (stitch xs (f+1)).1 (stitch xs (f+1)).2 k

def chooseLeft (xs : List Run) (k : ℕ) : ℕ → Σ i,LeftT i
  | 0 => ⟨1,xs,k⟩ | f+1 => ⟨2,(xs,k),f⟩
def splitLeft : Left → Σ i,LeftT i
  | .initial => ⟨0,()⟩
  | .later p xs k => chooseLeft (detach p xs).1 k (detach p xs).2

def leftEquiv : (Σ i,LeftT i) ≃ Left where
  toFun x := readLeft x.1 x.2
  invFun := splitLeft
  left_inv x := by
    obtain ⟨i,v⟩ := x
    fin_cases i
    · rfl
    · obtain ⟨xs,k⟩ := v
      change chooseLeft (detach (stitch xs 0).1 (stitch xs 0).2).1 k
        (detach (stitch xs 0).1 (stitch xs 0).2).2=_
      rw [detach_stitch]; rfl
    · obtain ⟨⟨xs,k⟩,f⟩ := v
      change chooseLeft (detach (stitch xs (f+1)).1 (stitch xs (f+1)).2).1 k
        (detach (stitch xs (f+1)).1 (stitch xs (f+1)).2).2=_
      rw [detach_stitch]; rfl
  right_inv l := by
    cases l with
    | initial => rfl
    | later p xs k =>
      have h := stitch_detach p xs
      simp only [splitLeft]
      generalize hh : detach p xs = a at *
      obtain ⟨ys,f⟩ := a
      cases f <;> simp only [chooseLeft,readLeft] <;> rw [h]

theorem left_weight (i : Fin 3) (v : LeftT i) : (LeftG i).w v=flank (readLeft i v) := by
  fin_cases i
  · rfl
  · obtain ⟨xs,k⟩ := v; have h := stitch_weight xs 0
    change blocks xs+(3+2*k)=_+_+(2*k+3); omega
  · obtain ⟨⟨xs,k⟩,f⟩ := v; have h := stitch_weight xs (f+1)
    change blocks xs+(3+2*k)+(1+1*f)=_+_+(2*k+3); omega

def RightT : Fin 3 → Type | 0 => Unit | 1 => ℕ × List Run | 2 => (ℕ × ℕ) × List Run
def RightG : (i : Fin 3) → Gr (RightT i)
  | 0 => Gr.atom 0 | 1 => coreG.prod listG | 2 => (coreG.prod (natG.shift 1)).prod listG
def readRight : (i : Fin 3) → RightT i → List Run
  | 0,_ => [] | 1,(k,xs) => (k,0)::xs | 2,((k,f),xs) => (k,f+1)::xs
def splitRight : List Run → Σ i,RightT i
  | [] => ⟨0,()⟩ | (k,0)::xs => ⟨1,k,xs⟩ | (k,f+1)::xs => ⟨2,(k,f),xs⟩

def rightEquiv : (Σ i,RightT i) ≃ List Run where
  toFun x := readRight x.1 x.2
  invFun := splitRight
  left_inv x := by obtain ⟨i,v⟩ := x; fin_cases i <;> rfl
  right_inv xs := by cases xs with | nil => rfl | cons q qs => obtain ⟨k,e⟩ := q; cases e <;> rfl

theorem right_weight (i : Fin 3) (v : RightT i) : (RightG i).w v=blocks (readRight i v) := by
  fin_cases i
  · rfl
  · obtain ⟨k,xs⟩ := v; change 3+2*k+blocks xs=2*k+3+0+blocks xs; omega
  · obtain ⟨⟨k,e⟩,xs⟩ := v; change 3+2*k+(1+1*e)+blocks xs=2*k+3+(e+1)+blocks xs; omega

end
end FibRun.IrregularSeries
