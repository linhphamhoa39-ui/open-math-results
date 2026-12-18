import FibRun.Hamilton.GrayDelta
import FibRun.Hamilton.Assemble

namespace FibRun.Hamilton

/-- The literal BKV list is a one-bit path in every width, with its prescribed end words. -/
theorem gray_Z (m : ℕ) : Trail (Z m) (V (m-1)) (V m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hs : m≤3
    · interval_cases m
      · exact Trail.single 0
      · exact Trail.single 0
      · exact Trail.single 0
      · exact (Trail.single 0).join (Trail.single 1) ⟨0,by decide⟩
    · apply assemble (by omega); intro r hr hle ho; exact deltaTrail (by omega) hr hle ho ih

/-- The Hamilton path uses the graph's padded-word language and the original bit adjacency. -/
theorem bkv_path (m : ℕ) : (Z m).Nodup ∧ (∀ x, x∈Z m ↔ Legal m x) ∧ (Z m).Chain' BitEdge :=
  ⟨nodup_Z m,fun _ => mem_Z,(gray_Z m).edges⟩

end FibRun.Hamilton
