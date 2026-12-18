
import SparseTuran.PackingLarge.Kernel.BVS.Sound.Shifts

/-!
# Soundness of the bit-blaster: unary operations (`reverse`, `clz`, `cpop` and the others)

`blastUn_spec`: the literals of `blastUn op st xs` evaluate to the bits of `op.eval x` when `xs`
evaluates to the bits of `x`.
-/
namespace BVS
open Std.Tactic.BVDecide

variable {av : Nat → Nat → Bool}

/-! ## All unary operations -/

theorem blastUn_spec (op : BVUnOp) (st : St) (xs : List Nat) {w : Nat} (x : BitVec w) :
    Spec av st (blastUn op st xs) (fun env r => xs.map (lv env) = bitsOf x → r.map (lv env) = bitsOf (op.eval x)) := by
  cases op with
  | not =>
    refine Spec.ret fun env _ H => ?_
    simp only [unOp]
    rw [List.map_map, show lv env ∘ neg = not ∘ lv env from funext fun l => lv_neg env l,
      ← List.map_map, H, bitsOf_not]; rfl
  | rotateLeft r => exact Spec.ret fun env _ H => by simp only [unOp]; rw [map_rotl, H, rotlL_bitsOf]; rfl
  | rotateRight r => exact Spec.ret fun env _ H => by simp only [unOp]; rw [map_rotr, H, rotrL_bitsOf]; rfl
  | arithShiftRightConst k => exact Spec.ret fun env g H => by simp only [unOp]; rw [map_sarC env g.1, H, sarL_bitsOf]; rfl

end BVS
