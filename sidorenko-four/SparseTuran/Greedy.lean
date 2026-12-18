import SparseTuran.Hypergraph

namespace SparseTuran.Hypergraph

variable {V : Type*} [DecidableEq V]

def Subcubic (H : Hypergraph V) : Prop := ∀ x ∈ H.vertices, H.degree x ≤ 3

structure Reduction (H : Hypergraph V) (C : Finset V) : Prop where
  within : C ⊆ H.vertices
  subcubic : (H.delete C).Subcubic
  removed : (H.delete C).edges.card + 4*C.card ≤ H.edges.card

theorem extend_step (H : Hypergraph V) (x : V) (hx : x ∈ H.vertices)
    {C : Finset V} (hc : Reduction (H.delete {x}) C) :
    let S := insert x C
    S ⊆ H.vertices ∧ (H.delete S).Subcubic ∧
    (H.delete S).edges.card + 4*C.card + H.degree x ≤ H.edges.card := by
  have he : (H.delete {x}).delete C = H.delete (insert x C) := by
    rw [delete_union,Finset.insert_eq]
  have a := hc.removed
  rw [he] at a
  refine ⟨Finset.insert_subset hx (fun _ h => (Finset.mem_sdiff.mp (hc.within h)).1),
    he ▸ hc.subcubic, ?_⟩
  have d := H.singleton_size x
  omega

theorem reduction_exists (H : Hypergraph V) : ∃ C, Reduction H C := by
  by_cases h : H.Subcubic
  · exact ⟨∅,by simp,by simpa using h,by simp⟩
  · unfold Subcubic at h
    push_neg at h
    obtain ⟨x,hx,hd⟩ := h
    have smaller : (H.delete {x}).vertices.card < H.vertices.card := by
      have := singleton_order hx; omega
    obtain ⟨C,hC⟩ := reduction_exists (H.delete {x})
    obtain ⟨a,b,d⟩ := extend_step H x hx hC
    have hxc : x ∉ C := fun g => (Finset.mem_sdiff.mp (hC.within g)).2 (by simp)
    exact ⟨insert x C,a,b, by rw [Finset.card_insert_of_not_mem hxc]; omega⟩
termination_by H.vertices.card

/-- The two published numerical bounds are used only on the residual or its
deletions. This record gives the numerical consequences at a putative witness. -/
theorem arithmetic {m c t i n e κ : ℕ}
    (ord : n+c+i = 7*m+3) (size : e+4*c+t = 7*m+2)
    (lift : 3*m+1 ≤ κ+c) (cm : 6*κ ≤ n+2*e) (hy : 12*κ ≤ 3*n+2*e) :
    t=0 ∧ i=0 ∧ (c=m ∨ c+1=m) := by omega

theorem weighted_bound {n e c n' e' τ' τ : ℕ}
    (ord : n'+c≤n) (size : e'+4*c≤e) (lift : τ≤τ'+c)
    (cm : 6*τ'≤n'+2*e') (hy : 12*τ'≤3*n'+2*e') :
    21*τ≤5*n+4*e := by omega

end SparseTuran.Hypergraph
