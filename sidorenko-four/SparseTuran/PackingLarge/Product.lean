import SparseTuran.PackingLarge.Local
import SparseTuran.PackingLarge.Split

namespace SparseTuran.PackingLarge

abbrev Placement := Four (BitVec 6)
def zero : Counts := ⟨0,0,0,0⟩
def full : Counts := ⟨3,3,3,3⟩

/-- The incidence counts are accumulated without overflow. Every local mask
is a set of triangle vertices and each vertex has capacity two. -/
inductive Packed : List Placement → Counts → Prop where
  | nil : Packed [] zero
  | cons {xs n} (x : Placement) (tail : Packed xs n)
      (localSize : atMostThree (counts x) = true) (localCap : capacity x 0 = true)
      (totalSize : atMostThree ((counts x).zip (·+·) n) = true) :
      Packed (x :: xs) ((counts x).zip (·+·) n)

theorem Packed.bounded (xs : Packed l n) : atMostThree n = true := by
  cases xs with
  | nil => decide
  | cons _ _ _ _ h => exact h

/-- Explicit witnesses are one actual minimum transversal of each triangle,
together with the labels assigned to that transversal. -/
inductive Realizes : List Placement → Demand → Prop where
  | nil : Realizes [] 0
  | cons {xs : List Placement} {s r : Demand} {x : Placement}
      (t : BitVec 6) (mem : t ∈ triTrans) (hit : hits s x t = true)
      (tail : Realizes xs r) : Realizes (x :: xs) (s ||| r)

theorem Packed.realize {xs n} (h : Packed xs n) {s} (hg : good n s = true) :
    Realizes xs s := by
  induction h generalizing s with
  | nil =>
    have hs : s = 0 := by
      simp only [good, zero, one, two, three] at hg
      kernel_bv
    subst s
    exact .nil
  | cons x tail ls _ _ ih =>
    obtain ⟨t,h1,h2⟩ := good_split _ _ _ ls tail.bounded hg
    obtain ⟨u,hu,hw⟩ := List.any_eq_true.mp (triangle_good x _ h1)
    have hr := Realizes.cons u hu hw (ih h2)
    have hid : (s &&& t) ||| (s &&& ~~~t) = s := by kernel_bv
    rw [hid] at hr
    exact hr

end SparseTuran.PackingLarge
