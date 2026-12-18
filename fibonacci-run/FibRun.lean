import FibRun.Sharp
import FibRun.Semantics

namespace FibRun

abbrev Source (n : ℕ) := {w : List Bool // w.length = n}

def imageVertex {n : ℕ} (u : Source n) : Vertex (3*n+1) :=
  ⟨encode u.1, by simpa only [u.2] using encode_good u.1⟩

/-- Distances in the actual one-coordinate-change graph of padded words. -/
def edgeDistances (n : ℕ) : Set ℕ := {d | ∃ u v : Source n,
  AdjIn u.1 v.1 ∧ (graph (3*n+1)).dist (imageVertex u) (imageVertex v) = d}

private theorem upper {n : ℕ} (u v : Source n) (h : AdjIn u.1 v.1) :
    (graph (3*n+1)).dist (imageVertex u) (imageVertex v) ≤
      if n ≤ 2 then 2*n else 2*n-2 := by
  let S := imageVertex u
  let T := imageVertex v
  have hs : S.1.card = n := (encode_card _).trans u.2
  have ht : T.1.card = n := (encode_card _).trans v.2
  change (graph _).dist S T ≤ _
  split
  · obtain ⟨_, hd⟩ := common_upper S T ∅ (Finset.empty_subset _) (Finset.empty_subset _) (by simp)
    simp only [Finset.card_empty, Nat.mul_zero, Nat.add_zero, hs, ht] at hd
    omega
  · have hn : 3 ≤ u.1.length := by rw [u.2]; omega
    obtain ⟨i, hi, hj⟩ := adjacent_share h hn
    obtain ⟨_, hd⟩ := common_upper S T {i}
      (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_subset_iff.mpr hj) (by simp)
    simp only [Finset.card_singleton, Nat.mul_one, hs, ht] at hd
    omega

/-- Sharp maximum dilation in Question 9.1, Eğecioğlu and Iršič (2021). -/
theorem dilation (n : ℕ) (hn : 0 < n) :
    IsGreatest (edgeDistances n) (if n ≤ 2 then 2*n else 2*n-2) := by
  constructor
  · obtain ⟨u, v, hu, hv, ha, hdist⟩ := extremal_input n hn
    let a : Source n := ⟨u, hu⟩
    let b : Source n := ⟨v, hv⟩
    exact ⟨a, b, ha, le_antisymm (upper a b ha)
      (hdist.trans (ham_le_dist (imageVertex a) (imageVertex b)))⟩
  · rintro d ⟨u, v, h, rfl⟩
    exact upper u v h

end FibRun
