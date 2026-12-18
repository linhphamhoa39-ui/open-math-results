import QUniform.Tracks.Finite
import QUniform.Tracks.Index.Registry

namespace QUniform.Tracks
open Data Index

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem metadata : ∀ i : Fin 372,
    ((chosen i).parent,(chosen i).zero,(chosen i).one)=descriptor i := by decide

private theorem roots : rootNumbers=rootIDs := by decide

private theorem instruction (q : ℕ) (hq : q=3 ∨ q=4) (s : Form)
    (hs : Good s) (hn : 0<width q s) :
    ∃ c : Clause, c.parent=typeAt q s ∧ c.zero=typeAt q (left q s) ∧
      c.one=((right q s).map (typeAt q)).getD 0 := by
  have r := representative q hq s hs hn
  have checked := bounded_test q hq _ r.good r.pos r.bounded
  let i : Fin 372 := ⟨number q (repr q s),by unfold number; omega⟩
  have numbers : ((chosen i).parent,(chosen i).zero,(chosen i).one)=
      expected q (repr q s) := (metadata i).trans (of_decide_eq_true checked)
  simp only [expected,Prod.mk.injEq] at numbers
  let f := if q=3 then profile3 else profile4
  have rightEq : (right q s).map (typeAt q)=(right q (repr q s)).map (typeAt q) := by
    simpa [Option.map_map,typeAt,f,Function.comp_def] using congrArg (Option.map f) r.rightKey
  exact ⟨_,numbers.1.trans (congrArg f r.selfKey.symm),
    numbers.2.1.trans (congrArg f r.leftKey.symm),numbers.2.2.trans (congrArg (·.getD 0) rightEq.symm)⟩

private theorem initial (q : ℕ) (hq : q=3 ∨ q=4) (s : Form) (hs : Good s) (hn : width q s=0) :
    predicate (typeAt q s) 0 (list q s) := by
  cases s with
  | o c h =>
    change c+h=0 at hn
    obtain ⟨rfl,rfl⟩ : c=0 ∧ h=0 := by omega
    rcases hq with rfl|rfl <;> exact zeroBundle
  | z a d =>
    change q*a+d=0 at hn
    change 0<a at hs
    rcases hq with rfl|rfl <;> omega
  | f n =>
    change n=0 at hn; subst n
    rcases hq with rfl|rfl <;> exact zeroBundle

/-- Every required profile is realized for the complete original suffix family. -/
theorem realized (q : ℕ) (hq : q=3 ∨ q=4) (n : ℕ) (s : Form) (hs : Good s) (hn : width q s=n) :
    predicate (typeAt q s) n (list q s) := by
  have hq2 : 2≤q := by omega
  induction n generalizing s with
  | zero => exact initial q hq s hs hn
  | succ n ih =>
    have pos : 0<width q s := by omega
    obtain ⟨c,hp,hl,hr⟩ := instruction q hq s hs pos
    have l : predicate c.zero n (list q (left q s)) := by
      rw [hl]; exact ih _ (left_good q s) (by rw [left_width,hn]; omega)
    rw [←hp,list_succ q hq2 s hs pos]
    cases he : right q s with
    | none =>
      simp [he] at hr
      have r : predicate c.one n [] := hr ▸ absentBundle
      simpa using c.sound l r
    | some t =>
      simp [he] at hr
      have r : predicate c.one n (list q t) := by
        rw [hr]; exact ih _ (right_good q s t he) (by rw [right_width q hq2 s t hs he,hn]; omega)
      simpa using c.sound l r

theorem path (q : ℕ) (hq : q=3 ∨ q=4) (n : ℕ) :
    GrayPath (Words q (.o n) n) := by
  have h := realized q hq n (.o n 0) trivial (by simp [width])
  simpa [list] using finish (roots ▸ root_mem q hq n) h

end QUniform.Tracks
