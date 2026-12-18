import FibRun.IrregularMark
import FibRun.IrregularEdges

namespace FibRun.IrregularSeries

open IrregularDegree

def Tag.runIndex : Tag → ℕ
  | .single => 0
  | .first k | .last k => k+1

/-- Run code before the marked downward edge. -/
def Mark.source (a : Mark) : RunCode :=
  a.left.whole a.p ((a.tag.runIndex,a.e)::a.right)

/-- Run code after the marked downward edge. -/
def Mark.target (a : Mark) : RunCode :=
  match a.tag with
  | .single => a.left.whole (a.p+3+a.e) a.right
  | .first k => a.left.whole (a.p+1) ((k,a.e+1)::a.right)
  | .last k => a.left.whole a.p ((k,a.e+2)::a.right)

private def firstMarks (p k e : ℕ) (rs : List Run) : List Mark :=
  match k with
  | 0 => [⟨.initial,p,e,.single,rs⟩]
  | j+1 => [⟨.initial,p,e,.first j,rs⟩,⟨.initial,p,e,.last j,rs⟩]

private def prepend (p k : ℕ) (a : Mark) : Mark :=
  { a with left := match a.left with
    | .initial => .later p [] k
    | .later q xs j => .later p ((k,q)::xs) j }

/-- Mark every possible downward endpoint of the specified run code, from left to right. -/
def marks (p : ℕ) : List Run → List Mark
  | [] => []
  | (k,e)::rs => firstMarks p k e rs ++ (marks e rs).map (prepend p k)

private theorem prepend_source (p k : ℕ) (a : Mark) :
    (prepend p k a).source = (p,(k,a.source.1)::a.source.2) := by
  obtain ⟨c,p',e,t,rs⟩ := a
  cases c <;> rfl

private theorem prepend_target (p k : ℕ) (a : Mark) :
    (prepend p k a).target = (p,(k,a.target.1)::a.target.2) := by
  obtain ⟨c,p',e,t,rs⟩ := a
  cases c <;> cases t <;> rfl

private theorem first_targets (p k e : ℕ) (rs : List Run) :
    (firstMarks p k e rs).map Mark.target = firstMoves p k e rs := by
  cases k with
  | zero => simp [firstMarks,firstMoves,Mark.target,Left.whole,show p+3+e=p+e+3 by omega]
  | succ k => rfl

theorem marks_targets (p : ℕ) (rs : List Run) :
    (marks p rs).map Mark.target = moves p rs := by
  induction rs generalizing p with
  | nil => rfl
  | cons pair rs ih =>
    obtain ⟨k,e⟩ := pair
    rw [marks,moves,List.map_append,first_targets,← ih e]
    simp [List.map_map,Function.comp_def,prepend_target]

private theorem source_of_first {a : Mark} {p k e : ℕ} {rs : List Run}
    (h : a ∈ firstMarks p k e rs) : a.source = (p,(k,e)::rs) := by
  cases k with
  | zero =>
    simp only [firstMarks,List.mem_singleton] at h
    subst a
    rfl
  | succ k =>
    simp only [firstMarks,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> rfl

theorem source_of_mem_marks {a : Mark} {p : ℕ} {rs : List Run}
    (h : a ∈ marks p rs) : a.source = (p,rs) := by
  induction rs generalizing p a with
  | nil => simp [marks] at h
  | cons pair rs ih =>
    obtain ⟨k,e⟩ := pair
    rcases List.mem_append.mp h with h|h
    · exact source_of_first h
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      rw [prepend_source,ih hb]

private theorem initial_mem (p e : ℕ) (t : Tag) (rs : List Run) :
    (⟨.initial,p,e,t,rs⟩ : Mark) ∈ marks p ((t.runIndex,e)::rs) := by
  cases t <;> simp [Tag.runIndex,marks,firstMarks]

theorem mem_marks_source (a : Mark) : a ∈ marks a.source.1 a.source.2 := by
  obtain ⟨c,p,e,t,rs⟩ := a
  cases c with
  | initial => exact initial_mem p e t rs
  | later s xs j =>
    induction xs generalizing s with
    | nil =>
      change _ ∈ firstMarks s j p _ ++ (marks p ((t.runIndex,e)::rs)).map (prepend s j)
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,initial_mem p e t rs,rfl⟩)
    | cons x xs ih =>
      obtain ⟨k,q⟩ := x
      change _ ∈ firstMarks s k q _ ++ (marks q (xs ++ (j,p)::(t.runIndex,e)::rs)).map (prepend s k)
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih q,rfl⟩)

theorem target_mem (a : Mark) : a.target ∈ moves a.source.1 a.source.2 := by
  rw [← marks_targets]
  exact List.mem_map.mpr ⟨a,mem_marks_source a,rfl⟩

/-- A downward edge has one marking, including the singleton-run case. -/
theorem existsUnique_mark {s t : RunCode} (h : t ∈ moves s.1 s.2) :
    ∃! a : Mark, a.source=s ∧ a.target=t := by
  rw [← marks_targets] at h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  refine ⟨a,⟨source_of_mem_marks ha,rfl⟩,?_⟩
  rintro b ⟨src,tgt⟩
  have hb := mem_marks_source b
  rw [src] at hb
  have nd : ((marks s.1 s.2).map Mark.target).Nodup := by rw [marks_targets]; exact moves_nodup _ _
  exact List.inj_on_of_nodup_map nd hb ha tgt

end FibRun.IrregularSeries
