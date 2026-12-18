import SparseTuran.PackingLarge.Compact
import SparseTuran.PackingLarge.KernelBVLarge

namespace SparseTuran.PackingLarge

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option bvs4.chunk 250
set_option bvs4.chunkHints 2400

/-- A residual core meeting at least one label admits an optimal choice after
which the triangle components can meet every outstanding demand. -/
theorem core_bridge (x : Four (BitVec 9))
    (hcap : capacity x 3 = true) (hsize : atMostThree (counts x) = true)
    (hpos : (x.a ||| x.b ||| x.c ||| x.d) ≠ 0) :
    coreTrans.any (fun t => good (remainder (counts x)) (needed t x)) = true := by
  generalize hr : remainder (counts x) = r
  rcases r with ⟨ra,rb,rc,rd⟩
  rcases x with ⟨a,b,c,d⟩
  simp only [coreTrans, List.any_cons, List.any_nil, Bool.or_false, counts, Four.map,
    wt, capacity, twice, thrice, atMostThree, good_needed, possible, remainder, Four.mk.injEq] at *
  kernel_bv_large

end SparseTuran.PackingLarge
