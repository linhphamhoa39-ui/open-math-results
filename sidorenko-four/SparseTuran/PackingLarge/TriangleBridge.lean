import SparseTuran.PackingLarge.Compact

namespace SparseTuran.PackingLarge

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option bvs4.chunk 250
set_option bvs4.chunkHints 2400

theorem triangle_bridge (x : Four (BitVec 6))
    (hcap : capacity x 0 = true) (hsize : atMostThree (counts x) = true)
    (hpos : (x.a ||| x.b ||| x.c ||| x.d) ≠ 0)
    (hpart : counts x ≠ ⟨3,3,3,3⟩) :
    triTrans.any (fun t => good (remainder (counts x)) (needed t x)) = true := by
  have hp : ¬ ((counts x).a = 3 ∧ (counts x).b = 3 ∧
      (counts x).c = 3 ∧ (counts x).d = 3) := by
    rintro ⟨ha,hb,hc,hd⟩
    apply hpart
    cases h : counts x with
    | mk a b c d => simp [h] at ha hb hc hd; simp [ha,hb,hc,hd]
  clear hpart
  rcases x with ⟨a,b,c,d⟩
  simp only [triTrans, List.any_cons, List.any_nil, Bool.or_false, counts, Four.map,
    wt, capacity, twice, thrice, atMostThree, good_needed, possible, remainder,
    Four.mk.injEq] at *
  kernel_bv

end SparseTuran.PackingLarge
