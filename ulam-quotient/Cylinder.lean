import Cylinder.Refutation
import Cylinder.Certificate

namespace Cylinder

/-- In the smallest allowed cylinder, 116v₁+v₂ is listed and is absent from the Ulam set. -/
theorem explicit_false_positive : Listed 3 116 ∧ ¬IsUlam 10 117 6 := by
  exact ⟨⟨1,2,6,rfl,by unfold Admissible; decide⟩,counterexample⟩

/-- Negation of the full quantified conjecture as printed. -/
theorem conjecture_false : ¬ (∀ e : Nat, 3 ≤ e → LatticeConjecture e) :=
  fun h => refuted_at_every_exponent (e:=3) (by decide) (h 3 (by decide))

end Cylinder
