import FibRun.Hamilton.ProfilePeriod
import FibRun.Hamilton.Coverage

namespace FibRun.Hamilton.LowProfile

theorem regular_Z : regular Z := ⟨fun _ _ h => Z_nonneg h,Z_ne_nil⟩

/-- The test skips exactly the groups whose suffix width makes their entire
literal row invisible. All remaining suffix lists have width at most seven. -/
def boundedDelta (m r : ℕ) := if 7≤m-r then star else summaryDelta Z m r

def bounded (m : ℕ) : Summary :=
  join (cat ((ids m 5 1).map (boundedDelta m)))
    (join (center m) (cat ((ids m 3 3).reverse.map (boundedDelta m))))

theorem bounded_correct (m : ℕ) (hm : 4≤m) : profile (Z m)=bounded m := by
  rw [full_groups hm]
  have each (s t r : ℕ) (h : r∈ids m s t) (hs : s=5 ∧ t=1 ∨ s=3 ∧ t=3) :
      summaryDelta Z m r=boundedDelta m r := by
    have q : r≤m ∧ s≤r ∧ r%4=t := by simpa [ids,Nat.lt_succ_iff] using h
    unfold boundedDelta
    split
    · apply delta_far Z regular_Z _ ‹7≤m-r› _ <;> rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    · rfl
  have asc := List.map_congr_left (l:=ids m 5 1) (fun r h=>each 5 1 r h (by decide))
  have desc := List.map_congr_left (l:=(ids m 3 3).reverse) (fun r h=>each 3 3 r (List.mem_reverse.mp h) (by decide))
  simp only [ascPart,descPart,bounded,asc,desc]

/-- Central directed cuts, in spatial order, indexed by word width m=n+2. -/
def centralEdges (m : ℕ) : List (ℤ × ℤ) :=
  match m%4 with
  | 3 => [(65,64),(72,73),(4,0),(2,6)]
  | 2 => [(73,72),(3,1),(0,8),(16,17)]
  | 1 => [(3,1),(66,67),(64,72)]
  | _ => [(1,0),(72,64),(64,65)]

/-- An ordinary A pivot at bit b uses width m=b+3. -/
def aEdge (m : ℕ) : ℤ × ℤ :=
  match m%4 with
  | 2 => (2,3)
  | 1 => (3,1)
  | 0 => (1,0)
  | _ => (0,2)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1200000 in
private theorem finiteTables (m : ℕ) (hm : m∈[15,18,21,24,27,30,32,33,34,35]) :
    (centralEdges m).Sublist (edgeList (bounded m)) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1200000 in
private theorem finiteA (m : ℕ) (hm : m∈[14,17,20,23,26,29,32,33,34,35]) :
    aEdge m ∈ edgeList (bounded m) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem reduce_width {m : ℕ} (hm : 32≤m) : profile (Z m)=profile (Z (32+m%4)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m<36
    · congr 2; omega
    have hp := profile_period (m:=m-4) (by omega) regular_Z
    rw [show m-4+4=m by omega] at hp
    exact hp.trans (by simpa only [show (m-4)%4=m%4 by omega] using ih (m-4) (by omega) (by omega))

theorem central_low {m : ℕ} (hm : 15≤m) (hm3 : m%3=0) :
    (centralEdges m).Sublist (edgeList (profile (Z m))) := by
  by_cases h : 32≤m
  · rw [reduce_width h,bounded_correct _ (by omega)]
    have hc : centralEdges m=centralEdges (32+m%4) := by
      simp only [centralEdges,show (32+m%4)%4=m%4 by omega]
    rw [hc]
    apply finiteTables
    simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
  · rw [bounded_correct _ (by omega)]
    apply finiteTables
    simp only [List.mem_cons,List.not_mem_nil,or_false]; omega

theorem ordinary_a_low {m : ℕ} (hm : 14≤m) (hm3 : m%3=2) :
    aEdge m ∈ edgeList (profile (Z m)) := by
  by_cases h : 32≤m
  · rw [reduce_width h,bounded_correct _ (by omega)]
    have hc : aEdge m=aEdge (32+m%4) := by simp only [aEdge,show (32+m%4)%4=m%4 by omega]
    rw [hc]
    apply finiteA
    simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
  · rw [bounded_correct _ (by omega)]
    apply finiteA
    simp only [List.mem_cons,List.not_mem_nil,or_false]; omega

end FibRun.Hamilton.LowProfile
