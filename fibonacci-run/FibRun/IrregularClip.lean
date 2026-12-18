import FibRun.IrregularPieces
import FibRun.IrregularKeys

namespace FibRun.IrregularSeries
open IrregularDegree

def clip (n : ℕ) := min n 1
def clipLeft := Option.map clip

theorem cut_bond (s z : ℕ) : bond (clip s) z=bond s z := by
  simp only [bond,clip]; split_ifs <;> omega

theorem cut_lcost (s : Option ℕ) (p : ℕ) : leftCost (clipLeft s) p=leftCost s p := by
  cases s <;> simp [clipLeft,leftCost,cut_bond]

theorem cut_score (s : Option ℕ) (r p e a : ℕ) :
    localScore (clipLeft s) (clip r) p e a=localScore s r p e a := by
  have h : bond e (clip r)=bond e r := by simp only [bond,clip]; split_ifs <;> omega
  simp only [localScore,h,cut_lcost]

theorem delta_cut_sides (t : IrregularDegree.End) (l : Option ℕ) (r p e k : ℕ) :
    delta t (clipLeft l) (clip r) p e k=delta t l r p e k := by
  have h : bond (p+3+e) (clip r)=bond (p+3+e) r := by simp only [bond,clip]; split_ifs <;> omega
  cases t <;> simp [delta,cut_score,cut_lcost,h]

set_option maxHeartbeats 8000000 in
theorem delta_cut_params (t : IrregularDegree.End) (l : Option ℕ) (r p e k : ℕ) :
    delta t l r (min p 2) (min e 2) (clip k)=delta t l r p e k := by
  cases l with
  | none =>
    by_cases hp : 0<p <;> by_cases he : 0<e <;> by_cases hr : 0<r <;>
      cases t <;> simp [delta,localScore,leftCost,bond,clip, *] <;> omega
  | some l =>
    by_cases hl : 0<l <;> by_cases hp : 0<p <;> by_cases he : 0<e <;> by_cases hr : 0<r <;>
      cases t <;> simp [delta,localScore,leftCost,bond,clip, *] <;> omega

theorem gap_flag (i : Fin 3) (x : GapT i) : min (readGap i x) 2=i.val := by
  fin_cases i <;> simp [readGap]

theorem lflag (i : Fin 3) (x : LeftT i) : clipLeft (readLeft i x).before=leftKey i := by
  fin_cases i
  · rfl
  · obtain ⟨xs,k⟩ := x; simp [readLeft,Left.before,clipLeft,stitch_gap,clip,leftKey]
  · obtain ⟨⟨xs,k⟩,f⟩ := x; simp [readLeft,Left.before,clipLeft,stitch_gap,clip,leftKey]

theorem rflag (i : Fin 3) (x : RightT i) : clip (nextGap (readRight i x))=rightKey i := by
  fin_cases i
  · rfl
  · obtain ⟨k,xs⟩ := x; rfl
  · obtain ⟨⟨k,f⟩,xs⟩ := x; simp [readRight,nextGap,clip,rightKey]

theorem tflags (i : Fin 5) (x : TagT i) :
    (readTag i x).side=(tagKey i).side ∧ clip (readTag i x).extra=(tagKey i).extra := by
  fin_cases i <;> simp [readTag,tagKey,Tag.side,Tag.extra,clip]

end FibRun.IrregularSeries
