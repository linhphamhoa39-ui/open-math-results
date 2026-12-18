import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Nat.Lattice
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

namespace SparseTuran

/-- The chosen four-element blocks meet the requirement on every k-set. -/
def Covers (v k : ℕ) (E : Finset (Finset (Fin v))) : Prop :=
  (∀ e ∈ E, e.card = 4) ∧
  ∀ S : Finset (Fin v), S.card = k → ∃ e ∈ E, e ⊆ S

/-- Sidorenko's T(v,k,4), defined from the original covering condition. -/
noncomputable def turan (v k : ℕ) : ℕ :=
  sInf {b : ℕ | ∃ E, Covers v k E ∧ E.card = b}

/-- A uniform family with a bound on the size of every independent set. -/
structure Blocks (V : Type*) [DecidableEq V] (b α : ℕ) where
  edges : Finset (Finset V)
  size : edges.card = b
  uniform : ∀ e ∈ edges, e.card = 4
  bound : ∀ S : Finset V, (∀ e ∈ edges, ¬ e ⊆ S) → S.card ≤ α

namespace Blocks

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {b a c d : ℕ}

def relabel (B : Blocks V b a) (f : V ≃ W) : Blocks W b a where
  edges := B.edges.map (Finset.mapEmbedding f.toEmbedding).toEmbedding
  size := by simpa using B.size
  uniform := by
    intro e h
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp h
    change (t.map f.toEmbedding).card = 4
    simpa using B.uniform t ht
  bound := by
    intro S h
    have hs := B.bound (S.map f.symm.toEmbedding) (by
      intro t ht g
      apply h (t.map f.toEmbedding) (Finset.mem_map.mpr ⟨t,ht,rfl⟩)
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨z,hz,hzy⟩ := Finset.mem_map.mp (g hy)
      change f.symm z = y at hzy
      simpa [← hzy] using hz)
    simpa using hs

private def left : Finset V ↪ Finset (V ⊕ W) :=
  (Finset.mapEmbedding Function.Embedding.inl).toEmbedding
private def right : Finset W ↪ Finset (V ⊕ W) :=
  (Finset.mapEmbedding Function.Embedding.inr).toEmbedding

def sum (B : Blocks V b a) (C : Blocks W c d) : Blocks (V ⊕ W) (b+c) (a+d) where
  edges := B.edges.map left ∪ C.edges.map right
  size := by
    have dis : Disjoint (B.edges.map (left (W:=W))) (C.edges.map (right (V:=V))) := by
      rw [Finset.disjoint_left]
      intro e h h'
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h
      obtain ⟨v,hv,he⟩ := Finset.mem_map.mp h'
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [B.uniform u hu]; decide)
      have hi : Sum.inl x ∈ left (W:=W) u := Finset.mem_map.mpr ⟨x,hx,rfl⟩
      rw [← he] at hi
      obtain ⟨y,_,hy⟩ := Finset.mem_map.mp hi
      cases hy
    rw [Finset.card_union_of_disjoint dis, Finset.card_map, Finset.card_map, B.size, C.size]
  uniform := by
    intro e h
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h
      change (u.map Function.Embedding.inl).card = 4
      simpa using B.uniform u hu
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp h
      change (v.map Function.Embedding.inr).card = 4
      simpa using C.uniform v hv
  bound := by
    intro S h
    have hL := B.bound S.toLeft (by
      intro u hu g
      apply h (left u) (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u,hu,rfl⟩))
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_toLeft.mp (g hy))
    have hR := C.bound S.toRight (by
      intro u hu g
      apply h (right u) (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨u,hu,rfl⟩))
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_toRight.mp (g hy))
    rw [← Finset.card_toLeft_add_card_toRight (u:=S)]
    omega

theorem upper {n k : ℕ} (B : Blocks (Fin n) b a) (hk : a < k) : turan n k ≤ b := by
  apply Nat.sInf_le
  refine ⟨B.edges,⟨B.uniform,?_⟩,B.size⟩
  intro S hS
  by_contra! h
  exact (by omega : ¬ S.card ≤ a) (B.bound S h)

end Blocks
end SparseTuran
