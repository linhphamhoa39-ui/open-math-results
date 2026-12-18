import SparseTuran.PackingLarge.KernelBV
import SparseTuran.PackingLarge.Labels

namespace SparseTuran.PackingLarge

set_option maxHeartbeats 0

/-- The size conditions on a missed family, evaluated directly on its four
Boolean membership flags. This avoids rebuilding an integer demand for every
candidate transversal during kernel checking. -/
def possible (n : Counts) (a b c d : Bool) : Bool :=
  let pair := (a && b) || (c && d) || ((a || b) && (c || d))
  let triple := ((a && b) && (c || d)) || ((a || b) && (c && d))
  let all1 := (!a || n.a ≥ 1) && (!b || n.b ≥ 1) && (!c || n.c ≥ 1) && (!d || n.d ≥ 1)
  let all2 := (!a || n.a ≥ 2) && (!b || n.b ≥ 2) && (!c || n.c ≥ 2) && (!d || n.d ≥ 2)
  let some2 := (a && n.a ≥ 2) || (b && n.b ≥ 2) || (c && n.c ≥ 2) || (d && n.d ≥ 2)
  let some3 := (a && n.a ≥ 3) || (b && n.b ≥ 3) || (c && n.c ≥ 3) || (d && n.d ≥ 3)
  all1 && !(a && b && c && d) && (!pair || some2) && (!triple || (all2 && some3))

private def tag (a b c d : Bool) : Demand :=
  (if a then 1 else 0) ||| (if b then 2 else 0) ||| (if c then 4 else 0) ||| (if d then 8 else 0)

private theorem good_tag (n : Counts) (a b c d : Bool) :
    good n (tag a b c d) = possible n a b c d := by
  rcases n with ⟨aa,bb,cc,dd⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [tag, good, one, two, three, possible] <;> kernel_bv

theorem good_needed (n : Counts) (t : BitVec w) (x : Four (BitVec w)) :
    good n (needed t x) = possible n (decide (t &&& x.a = 0)) (decide (t &&& x.b = 0))
      (decide (t &&& x.c = 0)) (decide (t &&& x.d = 0)) := by
  simpa only [tag, needed, decide_eq_true_eq] using (good_tag n (decide (t &&& x.a = 0))
    (decide (t &&& x.b = 0)) (decide (t &&& x.c = 0)) (decide (t &&& x.d = 0)))

end SparseTuran.PackingLarge
