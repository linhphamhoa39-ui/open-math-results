import ResetThreshold.GapClosure
import ResetThreshold.GapUpper
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

namespace ResetThreshold.Gap
open Path

private theorem covered_mono {j k t x y d e : ℤ} (hle : d≤e) (h : Covered j k t x y d) :
    Covered j k t x y e := by
  rcases h with h|h|h|h|h|h|h|h|h
  · left; omega
  · right; left; omega
  · right; right; left; omega
  · right; right; right; left; omega
  · right; right; right; right; left; omega
  · right; right; right; right; right; left; omega
  · right; right; right; right; right; right; left; omega
  · right; right; right; right; right; right; right; left; omega
  · right; right; right; right; right; right; right; right; omega

private theorem good_mono {j k t x y d e : ℤ} (hle : d≤e) (h : Good j k t x y d) :
    Good j k t x y e := by
  rcases h with h|h|⟨h,h'⟩
  · left; exact covered_mono hle h
  · right; left; exact covered_mono hle h
  · right; right; constructor <;> omega

private theorem good_pre {j k t x y a b d : ℤ} (hp : Domain j k t)
    (c : Bool) (hx : Incoming j k t c x a) (hy : Incoming j k t c y b)
    (h : Good j k t x y d) : Good j k t a b (d+1) := by
  rcases h with h|h|⟨h,h'⟩
  · exact closure hp c hx hy h
  · exact good_swap (closure hp c hy hx h)
  · right; right
    have ha := displacement hp c hx
    have hb := displacement hp c hy
    constructor <;> omega

private theorem merging_good {j k t : ℤ} (hp : Domain j k t) (w : List Bool)
    {a b : ℤ} (ha : inside j k t a) (hb : inside j k t b) (hne : a≠b)
    (he : walk j k t w a=walk j k t w b) : Good j k t a b (w.length:ℤ) := by
  induction w generalizing a b with
  | nil => exact (hne he).elim
  | cons c w ih =>
    by_cases hh : act j k t c a=act j k t c b
    · apply good_mono (d:=1) (by simp)
      exact collision hp ha hb hne c hh
    · obtain ⟨hj,hk,ht,hj'⟩ := hp
      have ht' : 2≤t := by omega
      have h := ih (act_inside hj hk ht' ha c) (act_inside hj hk ht' hb c) hh he
      simpa using good_pre ⟨hj,hk,ht,hj'⟩ c (incoming_act ⟨hj,hk,ht,hj'⟩ ha c)
        (incoming_act ⟨hj,hk,ht,hj'⟩ hb c) h

theorem merge_lower {j k t : ℤ} (hj : 2≤j) (hk : 2≤k) (ht : 2*k≤t)
    (hc : 2*(t-k)≤j) {x : ℤ} (hx : inside j k t x) (hne : x≠j+2*k)
    (w : List Bool) (he : walk j k t w x=walk j k t w (j+2*k)) :
    answer j k t ≤ (w.length:ℤ) := by
  let hp : Domain j k t := ⟨hj,hk,ht,hc⟩
  have htop : inside j k t (j+2*k) := ⟨by omega,by omega⟩
  rcases merging_good hp w hx htop hne he with h|h|⟨_,h⟩
  · have hh := (not_at_end hp h).2; omega
  · have hh := (not_at_end hp h).1; omega
  · omega

/-- A word compresses the distinguished state when some different valid initial
state reaches its image under that same word. -/
def Compresses (j k t : ℤ) (w : List Bool) : Prop :=
  ∃ x, Valid j k t x ∧ x≠Node.upper (j+2*k) ∧
    run j k t w x=run j k t w (.upper (j+2*k))

/-- The actual minimum length of a word compressing the specified end state. -/
noncomputable def tau (j k t : ℤ) : ℕ := sInf {n | ∃ w : List Bool, Compresses j k t w ∧ w.length=n}

theorem gap_exact {j k t : ℤ} (hj : 2≤j) (hk : 2≤k) (ht : 2*k≤t) (hc : 2*(t-k)≤j) :
    (tau j k t:ℤ)=answer j k t := by
  have ht' : 2≤t := by omega
  let top := Node.upper (j+2*k)
  have htop : Valid j k t top := ⟨by omega,by omega⟩
  obtain ⟨x,w,hx,hne,he,hl⟩ := merge_exists hj hk ht hc
  have hx' := valid_node hx
  have hw : Compresses j k t w := by
    refine ⟨node x,hx',?_,?_⟩
    · intro h; have h' := congrArg index h
      change index (node x)=j+2*k at h'
      rw [index_node] at h'; exact hne h'
    · have hh := walk_index hj hk ht' hx' w
      have hv := walk_index hj hk ht' htop w
      have hidx : index (run j k t w (node x))=index (run j k t w top) := by
        rw [hh,hv,index_node]; exact he
      rw [← node_index (run_valid hj hk ht' hx' w),← node_index (run_valid hj hk ht' htop w),hidx]
  let S : Set ℕ := {n | ∃ w : List Bool, Compresses j k t w ∧ w.length=n}
  have hmem : w.length∈S := ⟨w,hw,rfl⟩
  have hneS : S.Nonempty := ⟨_,hmem⟩
  have hhi : sInf S≤w.length := Nat.sInf_le hmem
  obtain ⟨w',⟨v,hv,hvne,hvmerge⟩,hvlen⟩ := Nat.sInf_mem hneS
  have hidx : index v≠j+2*k := by
    intro h
    have hi : index v=index top := h
    exact hvne ((node_index hv).symm.trans ((congrArg node hi).trans (node_index htop)))
  have he' := congrArg index hvmerge
  rw [walk_index hj hk ht' hv,walk_index hj hk ht' htop] at he'
  have hmin := merge_lower hj hk ht hc (index_inside hj hk ht' hv) hidx w' he'
  change ((sInf S:ℕ):ℤ)=_
  omega

/-- The three cases of Supplement Question K.4, with the answer written explicitly. -/
theorem question_K4 {j k t : ℤ} (hj : 2≤j) (hk : 2≤k) (ht : 2*k≤t) (hc : 2*(t-k)≤j) :
    (tau j k t:ℤ)=j+6*k-1+(if j<4*(t-k) then 0 else if t=2*k then 1 else 2) :=
  gap_exact hj hk ht hc

end ResetThreshold.Gap
