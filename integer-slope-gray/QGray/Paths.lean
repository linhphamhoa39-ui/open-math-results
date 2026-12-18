import Mathlib.Tactic.IntervalCases
import QGray.Base
import QGray.Induction

namespace QGray

theorem stages (k : ℕ) (hk : 3≤k) : Stage k := by
  induction k,hk using Nat.le_induction with
  | base => exact stage_three
  | succ k _ ih => exact stage_step ih

abbrev oddWords (k : ℕ) :=
  (family (.z 1) k).map (false::·) ++ (family (.o (2*k)) k).map (true::·)

private theorem short0 : Visits (family (.o 0) 0) (decode 0 0) (decode 0 0) := by
  refine ⟨⟨([0] : List ℕ).map (decode 0),?_,?_,?_,?_⟩⟩ <;> decide

private theorem short1 : Visits (oddWords 0) (decode 1 0) (decode 1 1) := by
  refine ⟨⟨([0,1] : List ℕ).map (decode 1),?_,?_,?_,?_⟩⟩ <;> decide

private theorem short2 : Visits (family (.o 2) 1) (decode 2 0) (decode 2 2) := by
  refine ⟨⟨([0,1,3,2] : List ℕ).map (decode 2),?_,?_,?_,?_⟩⟩ <;> decide

private theorem short3 : Visits (oddWords 1) (decode 3 1) (decode 3 4) := by
  refine ⟨⟨([1,0,2,6,7,5,4] : List ℕ).map (decode 3),?_,?_,?_,?_⟩⟩ <;> decide

private theorem short4 : Visits (family (.o 4) 2) (decode 4 0) (decode 4 9) := by
  refine ⟨⟨([0,2,3,1,5,4,12,13,15,14,10,8,9] : List ℕ).map (decode 4),?_,?_,?_,?_⟩⟩ <;> decide

private theorem short5 : Visits (oddWords 2) (decode 5 0) (decode 5 19) := by
  refine ⟨⟨([0,1,5,4,6,7,3,2,10,8,9,25,24,26,30,31,29,28,20,21,17,16,18,19] : List ℕ).map (decode 5),?_,?_,?_,?_⟩⟩ <;> decide

theorem even_path (k : ℕ) : ∃ u v, Route (.o (2*k)) k u v := by
  by_cases hk : 3≤k
  · obtain ⟨v,p,_,_,_⟩ := (stages k hk).joint k (by omega)
    exact ⟨E k,v,p⟩
  · interval_cases k
    · exact ⟨_,_,short0⟩
    · exact ⟨_,_,short2⟩
    · exact ⟨_,_,short4⟩

theorem odd_path (k : ℕ) : ∃ u v, Visits (oddWords k) u v := by
  by_cases hk : 3≤k
  · obtain ⟨v,p,_,_,_⟩ := (stages k hk).joint k (by omega)
    have b (t : Bool) : ∀ u v, Adj u v → Adj (t::u) (t::v) := by
      intro u v h; simpa only [Adj,differs,if_true] using h
    have left := (stages k hk).fixed.z1.rev.map (false::·) (b false)
    have right := p.map (true::·) (b true)
    exact ⟨_,_,left.append right (by simp [Adj,differs])⟩
  · interval_cases k
    · exact ⟨_,_,short1⟩
    · exact ⟨_,_,short3⟩
    · exact ⟨_,_,short5⟩

end QGray
