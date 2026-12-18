import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

namespace SparseTuran.HY.ThreePairs
open Finset

/-- Three labelled pairs of marked points. -/
abbrev Slot := Fin 3 × Fin 2

/-- Two slots inside the old block can be completed using one outside slot,
with all three rows represented. -/
abbrev Plan (S : Finset Slot) (a b : Slot) : Prop :=
  a ∈ S ∧ b ∈ S ∧ ∃ c : Slot, c ∉ S ∧ ∀ i : Fin 3, i = a.1 ∨ i = b.1 ∨ i = c.1

local instance (S : Finset Slot) (a b : Slot) : Decidable (Plan S a b) := by unfold Plan; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- The two alternatives share b. At most one of them can be a marked atomic pair. -/
theorem alternatives : ∀ S : Finset Slot, 3 ≤ S.card → S ≠ univ →
    ∃ a b d : Slot, a ≠ d ∧ Plan S a b ∧ Plan S d b := by decide

end SparseTuran.HY.ThreePairs
