import Mathlib.Data.Nat.Bitwise

namespace FibRun.Hamilton

/-- Integer encodings differ in one binary coordinate. Legal encodings are nonnegative. -/
def BitEdge (x y : ℤ) := ∃ k : ℕ, (x.toNat ^^^ y.toNat) = 2^k

theorem bitEdge_symm {x y : ℤ} : BitEdge x y → BitEdge y x := by
  rintro ⟨k,h⟩; exact ⟨k,(Nat.xor_comm _ _).trans h⟩

end FibRun.Hamilton
