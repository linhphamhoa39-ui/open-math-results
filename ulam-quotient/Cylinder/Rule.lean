import Std

namespace Cylinder

/-- The torsion modulus and the period in the proposed formula. -/
abbrev modulus (e : Nat) := 2^e + 2
abbrev period (e : Nat) := (2^e + 1) * modulus e

theorem modulus_gt_one (e : Nat) : 1 < modulus e := by
  have := Nat.two_pow_pos e
  unfold modulus; omega

/-- The binomial coefficients, by Pascal's recurrence. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n k + binom n (k+1)

/-- The three alternatives in Bade et al., §4.1, p. 28. -/
def Admissible (e p q r : Nat) : Prop :=
  q < 2^e+1 ∧ r < 2^e+2 ∧ r%2=0 ∧
  ((q=0 ∧ r=0) ∨ (p=0 ∧ q=1 ∧ r=0) ∨
    (let t := 2^e+1-r
     t<2^e ∧ q<2^e ∧ ((p=0 ∧ binom (q+t) t % 2=1) ∨
       (0<p ∧ q+t=2^e-1) ∨ (0<p ∧ q+t=2^e-3 ∧ p%4=1))))

def Coefficient (e p q r : Nat) : Nat := p*((2^e+1)*(2^e+2))+q*(2^e+2)+r

def Listed (e c : Nat) : Prop := ∃ p q r, c = Coefficient e p q r ∧ Admissible e p q r

/-- The published equivalence, in coordinates (total degree, first coefficient mod n).
`x` and `y` here stand for the source's x and y in `2x v₁ + y v₂`. -/
def ConjectureAt (e : Nat) (U : Nat → Nat → Prop) : Prop :=
  ∀ x y : Nat, U (2*x+y) ((2*x)%(2^e+2)) ↔
    ∃ c, Listed e c ∧ 2*x+y=c+1 ∧ (2*x)%(2^e+2)=c%(2^e+2)

end Cylinder
