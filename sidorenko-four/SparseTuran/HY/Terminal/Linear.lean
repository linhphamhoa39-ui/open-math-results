import SparseTuran.HY.Minimal

namespace SparseTuran.HY.Terminal

open Finset

variable {V : Type*} [DecidableEq V]

/-- Distinct edges have at most one common point. -/
def LinearFamily (E : Family V) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1

def Linear (H : Hypergraph V) : Prop := LinearFamily H.edges

theorem linear_sub {E F : Family V} (h : LinearFamily E) (sub : F ⊆ E) : LinearFamily F :=
  fun e he f hf ne => h e (sub he) f (sub hf) ne

theorem unique_edge {H : Hypergraph V} (lin : Linear H) {e f : Finset V} {x y : V}
    (he : e ∈ H.edges) (hf : f ∈ H.edges) (ne : x ≠ y) (xe : x ∈ e) (xf : x ∈ f)
    (ye : y ∈ e) (yf : y ∈ f) : e = f := by
  by_contra ef
  have sub : {x,y} ⊆ e ∩ f := insert_subset_iff.mpr
    ⟨mem_inter.mpr ⟨xe,xf⟩,singleton_subset_iff.mpr (mem_inter.mpr ⟨ye,yf⟩)⟩
  have cap := lin e he f hf ef
  have count := card_le_card sub
  simp [ne] at count
  omega

theorem linear_reduce {H : Hypergraph V} (lin : Linear H) (X Y : Finset V)
    (ok : H.CanReduce X Y) : Linear (H.reduce X Y ok) := by
  intro e he f hf different
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hf
  have sub : (a \ Y) ∩ (b \ Y) ⊆ a ∩ b := inter_subset_inter sdiff_subset sdiff_subset
  exact (card_le_card sub).trans (lin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
    (fun eq => different (congrArg (· \ Y) eq)))

/-- Every non-atomic recursive exception creates two overlapping edges in
its last defining operation. -/
theorem bad_linear_atom {G : Hypergraph V} (bad : Bad G) (lin : Linear G) : Atom G := by
  cases bad with
  | atom h => exact h
  | @fork P H e x y _ op =>
    have ex : x ∉ e := fun hx => op.left_new (P.contained e op.member hx)
    have ey : y ∉ e := fun hy => op.right_new (P.contained e op.member hy)
    have ne : insert x e ≠ insert y e := by
      intro eq
      have hx : x ∈ insert y e := eq ▸ mem_insert_self x e
      exact (mem_insert.mp hx).elim op.distinct ex
    have cap := lin (insert x e) (by simp [op.edges]) (insert y e) (by simp [op.edges]) ne
    have sub : e ⊆ insert x e ∩ insert y e :=
      fun _ hx => mem_inter.mpr ⟨mem_insert_of_mem hx,mem_insert_of_mem hx⟩
    have size := op.size
    have small := card_le_card sub
    omega
  | @join P Q H e f x _ _ op =>
    have xn : x ∉ e ∪ f := by
      intro h
      apply op.fresh
      exact union_subset_union (P.contained e op.left_mem) (Q.contained f op.right_mem) h
    have ne : insert x e ≠ e∪f := fun eq => xn (eq ▸ mem_insert_self x e)
    have cap := lin (insert x e) (by simp [op.edges]) (e ∪ f) (by simp [op.edges]) ne
    have sub : e ⊆ insert x e ∩ (e∪f) :=
      fun _ hx => mem_inter.mpr ⟨mem_insert_of_mem hx,mem_union_left _ hx⟩
    have size := op.left_size
    have small := card_le_card sub
    omega

theorem embedded_linear {H : Hypergraph V} (lin : Linear H) {F : Family V}
    (h : Embedded H F) : ∃ d ∈ H.edges, d.card = 2 ∧ F = {d} := by
  obtain ⟨sub,G,bad,rfl,_⟩ := h
  obtain ⟨d,ds,_,eq⟩ := bad_linear_atom bad (linear_sub lin sub)
  exact ⟨d,sub (eq.symm ▸ mem_singleton_self d),ds,eq⟩

/-- Atoms of a linear graph with at least two external edges have zero
correction; this includes the case with no two-edges. -/
theorem no_correction {H : Hypergraph V} (lin : Linear H)
    (safe : ∀ d ∈ H.edges, d.card = 2 → 2 ≤ (boundary H {d}).card) :
    2*b0 H + b1 H = 0 := by
  rw [← correction_eq_weighted]
  apply Nat.le_zero.mp
  apply Finset.sup_le
  intro M hM
  obtain ⟨sub,_⟩ := mem_collections.mp hM
  have term (F : Family V) (hF : F ∈ M) : credit H F = 0 := by
    obtain ⟨d,hd,two,rfl⟩ := embedded_linear lin (mem_candidates.mp (sub hF))
    have h := safe d hd two
    unfold credit
    omega
  simp [sum_eq_zero term]

theorem no_correction_of_long {H : Hypergraph V} (lin : Linear H)
    (long : ∀ d ∈ H.edges, 3 ≤ d.card) : 2*b0 H + b1 H = 0 :=
  no_correction lin (fun d hd eq => by have h := long d hd; omega)

end SparseTuran.HY.Terminal
