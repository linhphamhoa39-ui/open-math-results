import SparseTuran.PackingLarge.Kernel.BVS.Driver.SplitCheck
import Lean.Elab.Tactic.BVDecide.Frontend.BVDecide
open Lean Meta Elab Tactic
open Lean.Elab.Tactic.BVDecide Lean.Elab.Tactic.BVDecide.Frontend
namespace SparseTuran.PackingLarge
elab "kernel_bv_large" : tactic => do
  IO.FS.withTempFile fun _ path => do
    let ctx ← TacticContext.new path {timeout := 300}
    liftMetaFinishingTactic fun goal => do
      let some g ← Normalize.bvNormalize goal ctx.config | return
      let result ← closeWithBVReflection g fun _ rr _ => do
        BVS.Driver4.addDefn ctx.exprDef (mkConst ``Std.Tactic.BVDecide.BVLogicalExpr) rr.expr
        let (proof,stats) ← BVS.Driver6.proveSplit ctx.exprDef (mkConst ctx.exprDef) rr.bvExpr
        logInfo m!"kernel LRAT: {stats.summary}"
        return .ok ⟨proof, ""⟩
      if let .error _ := result then throwError "failed to prove unsatisfiability"
end SparseTuran.PackingLarge
