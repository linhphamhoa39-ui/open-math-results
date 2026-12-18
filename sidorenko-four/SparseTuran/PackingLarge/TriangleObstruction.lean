import SparseTuran.PackingLarge.TriangleBridge
import SparseTuran.PackingLarge.Product

namespace SparseTuran.PackingLarge

def isEmpty (x : Four (BitVec w)) : Prop := (x.a ||| x.b ||| x.c ||| x.d) = 0

theorem remain_of_full (x n : Counts) (h : x.zip (·+·) n = full) :
    n = remainder x := by
  rcases x with ⟨a,b,c,d⟩
  rcases n with ⟨e,f,g,i⟩
  simp only [Four.zip, full, remainder, Four.map, Four.mk.injEq] at *
  kernel_bv

private theorem empty_counts (x : Placement) (h : isEmpty x) : counts x = zero := by
  rcases x with ⟨a,b,c,d⟩
  simp only [isEmpty, counts, zero, wt, Four.map, Four.mk.injEq] at *
  kernel_bv

private theorem counts_empty (x : Placement) (h : counts x = zero) : isEmpty x := by
  rcases x with ⟨a,b,c,d⟩
  simp only [isEmpty, counts, zero, wt, Four.map, Four.mk.injEq] at *
  kernel_bv

private theorem sum_zero (x n : Counts) (h1 : atMostThree x = true)
    (h2 : atMostThree n = true) (h : x.zip (·+·) n = zero) : x = zero ∧ n = zero := by
  rcases x with ⟨a,b,c,d⟩
  rcases n with ⟨e,f,g,i⟩
  simp only [atMostThree, Four.zip, zero, Four.mk.injEq] at *
  kernel_bv

private theorem Packed.empty {xs n} (h : Packed xs n) (hn : n = zero) :
    ∀ x ∈ xs, isEmpty x := by
  induction h with
  | nil => simp
  | cons x tail hl _ _ ih =>
    obtain ⟨h1,h2⟩ := sum_zero _ _ hl tail.bounded hn
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨counts_empty x h1, ih h2⟩

private theorem saturated (x : Placement) (hc : capacity x 0 = true)
    (h : counts x = full) : twice x = 63 := by
  rcases x with ⟨a,b,c,d⟩
  simp only [capacity, twice, thrice, counts, Four.map, wt, full, Four.mk.injEq] at *
  kernel_bv

/-- A blocked star in a union of triangles uses every available incidence
on exactly one triangle. The other placements have no vertices. -/
theorem blocked_triangles {xs n} (h : Packed xs n) (hn : n = full)
    (bad : ¬ Realizes xs 15) :
    ∃ pre x post, xs = pre ++ x :: post ∧ counts x = full ∧ twice x = 63 ∧
      ∀ y ∈ pre ++ post, isEmpty y := by
  induction h with
  | nil => exact (show zero ≠ full by decide) hn |>.elim
  | @cons tl tn x tail hl hc _ ih =>
    have remn := remain_of_full _ _ hn
    by_cases he : isEmpty x
    · have hx := empty_counts x he
      have hr : remainder zero = full := by decide
      have hn' := remn.trans ((congrArg remainder hx).trans hr)
      have bad' : ¬ Realizes tl 15 := by
        intro htail
        have hw : hits 0 x 5 = true := by simp [hits]
        exact bad (Realizes.cons 5 (by decide) hw htail)
      obtain ⟨pre,y,post,hh,hy,hy',hrest⟩ := ih hn' bad'
      refine ⟨x::pre,y,post,by simp [hh],hy,hy',?_⟩
      simpa using And.intro he hrest
    · by_cases hf : counts x = full
      · have hr : remainder full = zero := by decide
        have hz := remn.trans ((congrArg remainder hf).trans hr)
        exact ⟨[],x,_,rfl,hf,saturated x hc hf,tail.empty hz⟩
      · obtain ⟨t,ht,ht'⟩ := List.any_eq_true.mp (triangle_bridge x hc hl he hf)
        rw [← remn] at ht'
        have hr := tail.realize ht'
        have hh : hits (~~~needed t x) x t = true := by
          unfold hits
          generalize needed t x = b
          kernel_bv
        have hw := Realizes.cons t ht hh hr
        have hi : (~~~needed t x) ||| needed t x = 15 := by
          generalize needed t x = b
          kernel_bv
        rw [hi] at hw
        exact (bad hw).elim

end SparseTuran.PackingLarge
