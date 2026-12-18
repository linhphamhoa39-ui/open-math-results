import Cylinder.Lattice
import Cylinder.Rule
import Cylinder.Compute

namespace Cylinder

/-- The conjecture using equality of the source's lattice classes. -/
def LatticeConjecture (e : Nat) : Prop :=
  let n := 2^e+2
  ∀ x y : Nat, IsUlam n (2*x+y) ((2*x)%n) ↔
    ∃ p q r, Admissible e p q r ∧ LatticeRel n (2*x,y) (Coefficient e p q r,1)

/-- Passage to degree and residue is an equivalence on both sides of the conjecture. -/
theorem latticeConjecture_iff (e : Nat) :
    LatticeConjecture e ↔ ConjectureAt e (IsUlam (2^e+2)) := by
  unfold LatticeConjecture ConjectureAt
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  apply iff_congr Iff.rfl
  constructor
  · rintro ⟨p,q,r,ha,hl⟩
    obtain ⟨hd,hr⟩ := Prod.mk.inj (coord_eq_iff.mpr hl)
    exact ⟨_,⟨p,q,r,rfl,ha⟩,hd,hr⟩
  · rintro ⟨c,⟨p,q,r,rfl,ha⟩,hd,hr⟩
    exact ⟨p,q,r,ha,coord_eq_iff.mp (Prod.ext hd hr)⟩

end Cylinder
