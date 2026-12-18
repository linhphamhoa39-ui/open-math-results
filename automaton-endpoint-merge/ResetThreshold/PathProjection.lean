import ResetThreshold.PathGrid
import Mathlib.Data.ZMod.Basic

namespace ResetThreshold.Path

/-- One rotation uses the word ab. -/
def rotate (j k t : ℤ) (i : Node) := step j k t false (step j k t true i)

/-- The number of ab rotations until the node joins the upper cycle. -/
def height (k t : ℤ) : Node → ℤ
  | .joint => t
  | .upper d => if d%2=0 then max (k-d/2) 0 else 0
  | .lower d => if d%2=0 then t-d/2 else d/2+1

/-- Rotation phase with a change of origin before the lower endpoint is traversed. -/
def projection (k t : ℤ) : Node → ℤ
  | .joint => delta k t
  | .upper d => phase k d
  | .lower d => phase k d+(if d%2=0 then delta k t else 0)

def letters : ℕ → List Bool
  | 0 => []
  | n+1 => true::false::letters n

@[simp] theorem letters_length (n : ℕ) : (letters n).length=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [letters,ih]; omega

theorem run_append (j k t : ℤ) (i : Node) (w v : List Bool) :
    run j k t (w++v) i = run j k t v (run j k t w i) := by simp [run]

theorem run_valid {j k t : ℤ} (hj : 2≤j) (hk : 2≤k) (ht : 2≤t)
    {i : Node} (hi : Valid j k t i) (w : List Bool) : Valid j k t (run j k t w i) := by
  induction w generalizing i with
  | nil => exact hi
  | cons c w ih => exact ih (step_valid hj hk ht hi c)

theorem height_limit {j k t : ℤ} (_hj : 2≤j) (hk : 2≤k) (ht : 2≤t) {i : Node}
    (hi : Valid j k t i) : 0≤height k t i ∧ height k t i≤max k t := by
  cases i <;> simp only [Valid,height] at * <;> (try split_ifs) <;> constructor <;> omega

set_option maxHeartbeats 3000000 in
private theorem rotation_rule {j k t : ℤ} (hj : 2≤j) (hk : 2≤k) (ht : 2≤t) {i : Node}
    (hi : Valid j k t i) :
    height k t (rotate j k t i)=max (height k t i-1) 0 ∧
    let d := projection k t (rotate j k t i)+1-projection k t i
    d=0 ∨ d=rankCycle j k ∨ d= -rankCycle j k := by
  cases i <;> simp only [Valid,rotate,step,if_true,if_false,Bool.false_eq_true] at * <;>
    (try split_ifs) <;> (try simp only [step,if_false,Bool.false_eq_true]) <;> (try split_ifs) <;>
    (try simp only [height,projection,phase,delta,rankCycle]) <;> (try split_ifs) <;>
    constructor <;> omega

private theorem wrap {n : ℕ} {r a b : ℤ} (hn : (n:ℤ)=r)
    (h : a-b=0 ∨ a-b=r ∨ a-b= -r) :
    (a : ZMod n)=(b : ZMod n) := by
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub a b n).2
  rw [hn]; rcases h with h | h | h
  · exact ⟨0,by omega⟩
  · exact ⟨-1,by omega⟩
  · exact ⟨1,by omega⟩

theorem rotated {j k t : ℤ} (hj : 2≤j) (hk : 2≤k) (ht : 2≤t)
    {n : ℕ} (hn : (n:ℤ)=rankCycle j k) (N : ℕ) {i : Node} (hi : Valid j k t i) :
    let dest := run j k t (letters N) i
    height k t dest=max (height k t i-N) 0 ∧
    (projection k t dest : ZMod n)=(projection k t i : ZMod n)-(N : ZMod n) := by
  induction N generalizing i with
  | zero =>
    simp only [letters,run,List.foldl_nil,Nat.cast_zero,sub_zero]
    exact ⟨(max_eq_left (height_limit hj hk ht hi).1).symm,True.intro⟩
  | succ N ih =>
    let v := rotate j k t i
    have hv : Valid j k t v := step_valid hj hk ht (step_valid hj hk ht hi true) false
    obtain ⟨hh,hp⟩ := rotation_rule hj hk ht hi
    have he := wrap (a:=projection k t v+1) (b:=projection k t i) hn hp
    push_cast at he
    have ⟨h₁,h₂⟩ := ih hv
    change height k t (run j k t (letters N) v)=_ ∧ (projection k t (run j k t (letters N) v) : ZMod n)=_
    change height k t v=max (height k t i-1) 0 at hh
    refine ⟨by rw [h₁,hh]; omega,?_⟩
    rw [h₂,Nat.cast_succ]
    linear_combination he

/-- Raw phases on the cycle occupy a complete interval of length r, with one node per phase. -/
private theorem cycle_range {j k t : ℤ} (hj : 2≤j) (_hk : 2≤k) (ht : 2≤t) {i : Node}
    (hi : Valid j k t i) (hz : height k t i=0) :
    -((j+2*k)/2)≤projection k t i ∧ projection k t i< -((j+2*k)/2)+rankCycle j k := by
  cases i <;> simp only [Valid,height,projection,phase,rankCycle] at * <;>
    (try split_ifs at *) <;> constructor <;> omega

private theorem cycle_identify {j k t : ℤ} (_hj : 2≤j) (hk : 2≤k) (ht : 2≤t)
    {i h : Node} (hi : Valid j k t i) (hh : Valid j k t h)
    (h₁ : height k t i=0) (h₂ : height k t h=0)
    (he : projection k t i=projection k t h) : i=h := by
  cases i <;> cases h <;> simp only [Valid,height,projection,phase] at * <;>
    (try split_ifs at *) <;> first | rfl | congr 1; omega

theorem cycle_injective {j k t : ℤ} (hj : 2≤j) (hk : 2≤k) (ht : 2≤t)
    {n : ℕ} (hn : (n:ℤ)=rankCycle j k) {i h : Node}
    (hi : Valid j k t i) (hh : Valid j k t h) (h₁ : height k t i=0) (h₂ : height k t h=0)
    (he : (projection k t i : ZMod n)=(projection k t h : ZMod n)) : i=h := by
  obtain ⟨z,hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).1 he
  obtain ⟨ha,hb⟩ := cycle_range hj hk ht hi h₁
  obtain ⟨hc,hd⟩ := cycle_range hj hk ht hh h₂
  rw [hn] at hz
  have hr : 0≤rankCycle j k := by unfold rankCycle; omega
  apply cycle_identify hj hk ht hi hh h₁ h₂
  by_cases hneg : z<0
  · have hbad := mul_nonneg hr (show 0≤ -1-z by omega)
    nlinarith only [ha,hb,hc,hd,hz,hbad]
  · by_cases hpos : 0<z
    · have hbad := mul_nonneg hr (show 0≤z-1 by omega)
      nlinarith only [ha,hb,hc,hd,hz,hbad]
    · have hzero : z=0 := by omega
      rw [hzero,mul_zero] at hz; omega

set_option maxHeartbeats 3000000 in
private theorem reflected_rule {j k t : ℤ} (hj : 2≤j) (hk : 2≤k) (ht : 2≤t) {i : Node}
    (hi : Valid j k t i) (hz : height k t i=0) :
    let diff := projection k t (step j k t true i)-((1-k)-projection k t i +
      (if i=Node.upper 1 then delta k t else 0))
    diff=0 ∨ diff=rankCycle j k ∨ diff= -rankCycle j k := by
  cases i <;> simp only [step,Valid,if_true,projection,height,phase,delta,rankCycle,
    Node.upper.injEq,reduceCtorEq,if_false] at * <;>
    (try split_ifs at *) <;> (try simp only [projection,phase,delta]) <;>
    (try split_ifs) <;> omega

theorem reflected {j k t : ℤ} (hj : 2≤j) (hk : 2≤k) (ht : 2≤t)
    {n : ℕ} (hn : (n:ℤ)=rankCycle j k) {i : Node} (hi : Valid j k t i) (hz : height k t i=0) :
    (projection k t (step j k t true i) : ZMod n) =
      ((1-k : ℤ):ZMod n)-(projection k t i:ZMod n) +
      (if (projection k t i:ZMod n)=((1-k:ℤ):ZMod n) then (delta k t:ZMod n) else 0) := by
  have hraw := reflected_rule hj hk ht hi hz
  have hwrap := wrap hn hraw
  have h1 : projection k t (.upper 1)=1-k := by simp [projection,phase]; omega
  have hv : Valid j k t (.upper 1) := ⟨by decide,by omega⟩
  have hh : height k t (.upper 1)=0 := by simp [height]
  by_cases hp : i=Node.upper 1
  · subst i; simpa [h1] using hwrap
  · have hne : (projection k t i : ZMod n)≠((1-k:ℤ):ZMod n) := by
      intro he; rw [← h1] at he
      exact hp (cycle_injective hj hk ht hn hi hv hz hh he)
    rw [if_neg hne]; simpa [hp] using hwrap

end ResetThreshold.Path
