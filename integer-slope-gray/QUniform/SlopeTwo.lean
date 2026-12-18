import QUniform.Language
import QUniform.Splice
import QGray

namespace QUniform

private theorem tail_two_iff (w : Word) : Tail 2 w ↔ QGray.Language.Tail w := by
  constructor
  · intro h; induction h with
    | finish a => exact .finish a
    | block a b hb _ ih => exact .block a b hb ih
  · intro h; induction h with
    | finish a => exact .finish a
    | block a b hb _ ih => exact .block a b hb ih

private theorem original_two_iff (w : Word) : Original 2 w ↔ QGray.Language.Original w := by
  constructor
  · rintro ⟨b,t,h,he⟩; exact ⟨b,t,(tail_two_iff t).mp h,he⟩
  · rintro ⟨b,t,h,he⟩; exact ⟨b,t,(tail_two_iff t).mpr h,he⟩

theorem edge_two_iff (u v : Word) : QGray.Adj u v ↔ Edge u v := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a u ih =>
    cases v with
    | nil => rfl
    | cons b v => cases a <;> cases b <;> simp [Edge,oneBit,QGray.Adj,QGray.differs,ih]

/-- The literal slope-two spanning paths, transported to the shared state language. -/
theorem small_slope_two (n : ℕ) : GrayPath (Words 2 (.o n) n) := by
  obtain ⟨_,_,p⟩ := QGray.visits_all n
  obtain ⟨ls,hs,ha,_,_⟩ := p.exists_list
  refine ⟨ls,(List.perm_ext_iff_of_nodup (hs.nodup_iff.mpr (QGray.Language.wordsAt_nodup n))
    (words_nodup _ _ _)).mpr ?_,ha.imp (fun u v h => (edge_two_iff u v).mp h)⟩
  intro w
  rw [hs.mem_iff,QGray.Language.wordsAt_mem,unrestricted_mem 2 (by decide),original_two_iff]

end QUniform
