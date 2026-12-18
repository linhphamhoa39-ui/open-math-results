import FibRun.Hamilton.GrayColumns

namespace FibRun.Hamilton
open OneGray

/-- When the shorter suffix is empty, both rows consist solely of singleton copies. -/
theorem emptyBoundary {a : ℕ} (ha : 0<a) :
    Trail (((upto a).flatMap (slab 1))++((upto (a+1)).flatMap (slab 0)).reverse) 2 1 := by
  have lhs := pointRow (k:=1) (n:=a) (by rfl) ha
  have rhs := (pointRow (k:=0) (n:=a+1) (by rfl) (by omega)).rev
  exact lhs.join rhs (Q_across a 0 ⟨by omega,by decide⟩)

/-- Length-three suffixes alternate while length-two suffixes are singletons. -/
theorem twoBoundary {a : ℕ} (ha : 0<a) (even : a%2=0) :
    Trail (((upto a).flatMap (fun j => if (j-1)%2=0 then slab 3 j else (slab 3 j).reverse)) ++
      ((upto (a+1)).flatMap (slab 2)).reverse) 8 4 := by
  have h3 : GoodZ 3 := by
    change Trail [0,1] 0 1
    exact (Trail.single 0).join (Trail.single 1) ⟨0,by decide⟩
  have lhs := slabRow (n:=a) h3 (fun j => j-1) ?_ ha
  · have rhs := (pointRow (k:=2) (n:=a+1) (by rfl) (by omega)).rev
    simp only [show (1-1:ℕ)%2=0 by decide,show ¬(a-1)%2=0 by omega,if_true,if_false] at lhs
    exact lhs.join rhs (Q_across a 2 ⟨by omega,by decide⟩)
  · intro i hi; dsimp; omega

/-- The two boundary words in every paired singleton column differ at the units bit. -/
private theorem pairTrail (j : ℕ) : Trail (slab 0 (j+1)++slab 1 j) (Q (j+1) 0 0) (Q j 1 0) := by
  have hl : Trail (slab 0 (j+1)) (Q (j+1) 0 0) (Q (j+1) 0 0) := Trail.single _
  have hr : Trail (slab 1 j) (Q j 1 0) (Q j 1 0) := Trail.single _
  exact hl.join hr (bitEdge_symm (Q_across j 0 ⟨by omega,by decide⟩))

/-- The last odd pivot of an even width includes all three final groups. -/
theorem evenBoundary {a : ℕ} (ha : 0<a) (s : ℕ → ℕ) (par : ∀ i,1 ≤ i → s (i+1)%2≠s i%2)
    (endEven : s a%2=0) :
    let base := ((upto a).flatMap (slab 2)) ++ slab 1 (a+1) ++
      ((upto a).flatMap (fun j => if s j%2=0 then slab 0 (j+1)++slab 1 j else (slab 0 (j+1)++slab 1 j).reverse)).reverse
    Trail base 4 (if s 1%2=0 then Q 2 0 0 else Q 1 1 0) := by
  have lhs := pointRow (k:=2) (n:=a) (by rfl) ha
  have mid : Trail (slab 1 (a+1)) (Q (a+1) 1 0) (Q (a+1) 1 0) := Trail.single _
  have hpair := (alternate (n:=a) (f:=fun j => slab 0 (j+1)++slab 1 j)
    (A:=fun j => Q (j+1) 0 0) (B:=fun j => Q j 1 0) s ha par (fun j _ _ => pairTrail j)
    (fun j _ _ => Q_step _ _ ⟨by omega,by decide⟩) (fun j _ _ => Q_step _ _ ⟨by omega,by decide⟩)).rev
  rw [if_pos endEven] at hpair
  exact (lhs.join mid (Q_across a 1 ⟨by omega,by decide⟩)).join hpair
    (bitEdge_symm (Q_step a 1 ⟨by omega,by decide⟩))

end FibRun.Hamilton
