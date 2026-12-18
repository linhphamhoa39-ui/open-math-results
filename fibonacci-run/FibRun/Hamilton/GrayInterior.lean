import FibRun.Hamilton.GrayColumns

namespace FibRun.Hamilton
open OneGray

/-- Odd pivots of residue one use two alternating rows meeting across one bit. -/
theorem ordinaryAscending {k a : ℕ} (odd : a%2=1) (hk : GoodZ k) (hk' : GoodZ (k+1)) :
    Trail (((upto a).flatMap (fun j => if j%2=0 then slab (k+1) j else (slab (k+1) j).reverse)) ++
      ((upto (a+1)).flatMap (fun j => if j%2=0 then slab k j else (slab k j).reverse)).reverse)
      (Q 1 (k+1) (V (k+1))) (Q 1 k (V k)) := by
  have h₁ := slabRow (n:=a) hk' id (fun j _ => by dsimp; omega) (by omega)
  have h₂ := (slabRow (n:=a+1) hk id (fun j _ => by dsimp; omega) (by omega)).rev
  simp only [id,show ¬(1:ℕ)%2=0 by decide,show ¬a%2=0 by omega,show (a+1)%2=0 by omega,if_false,if_true,Nat.add_sub_cancel] at h₁ h₂
  exact h₁.join h₂ (Q_across a k (fit_V k))

/-- Interior pivots of residue three carry the same unknown second suffix across adjacent
copies. Only its one-bit adjacency to the common first suffix is used. -/
theorem ordinaryDescending {k a : ℕ} (hk : 3≤k) (ha : 0<a) (even : a%2=0) (h : GoodZ k) (h' : GoodZ (k+1)) :
    Trail (((upto (a+1)).flatMap (fun i => (slab k i).take 1)) ++
      ((upto a).reverse.flatMap (fun i => if i%2=0 then (slab k (i+1)).tail++slab (k+1) i
        else ((slab k (i+1)).tail++slab (k+1) i).reverse)) ++ (slab k 1).tail)
      (Q 1 k (V (k-1))) (Q 1 k (V k)) := by
  obtain ⟨c,ec,tc⟩ := h.tail_of_two (two_le_length_Z hk)
  have hc : Fits k c := fits_Z (List.mem_of_mem_tail (List.mem_of_mem_head? (by rw [tc.head]; simp)))
  have tailtr (j : ℕ) : Trail (slab k j).tail (Q j k c) (Q j k (V k)) := by
    have t : (slab k j).tail=(Z k).tail.map (Q j k) := by cases he : Z k <;> simp [slab,he]
    rw [t]; apply tc.translated; intro u hu v hv euv
    change BitEdge (Q j k u) (Q j k v)
    rw [Q_form,Q_form]; have fu := fits_Z (List.mem_of_mem_tail hu); have fv := fits_Z (List.mem_of_mem_tail hv)
    exact bitEdge_prefix _ _ fu.1 fu.2 fv.1 fv.2 euv
  have src (j : ℕ) : BitEdge (Q j k (V (k-1))) (Q j k c) := by
    rw [Q_form,Q_form]; exact bitEdge_prefix _ _ (fit_Vprev k).1 (fit_Vprev k).2 hc.1 hc.2 ec
  exact trimmedDiagonal ha even (slab (k+1)) (slab k) (fun j => Q j k (V (k-1))) (fun j => Q j k (V k))
    (fun j => Q j k c) (fun j => Q j (k+1) (V k)) (fun j => Q j (k+1) (V (k+1)))
    (fun j => by simpa only [Nat.add_sub_cancel] using slabTrail h' j) (slabTrail h) tailtr src
    (fun j => Q_step _ _ (fit_Vprev k)) (fun j => Q_step _ _ hc) (fun j => Q_step _ _ (fit_V (k+1)))
    (fun j => bitEdge_symm (Q_across j k (fit_V k)))

end FibRun.Hamilton
