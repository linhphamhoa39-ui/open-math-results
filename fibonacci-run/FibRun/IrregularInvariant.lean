import FibRun.IrregularBridge
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace FibRun.IrregularSeries
open RunCount IrregularDegree

noncomputable section

instance orientedFinite (n d : ℕ) : Finite (Oriented n d) := by
  classical
  let f (x : Oriented n d) : ↥(hosts n) × ↥(hosts n) :=
    (⟨x.val.1,x.property.1⟩,⟨x.val.2,(neighbor_iff.mp x.property.2.1).1⟩)
  apply Finite.of_injective f
  intro x y h
  exact Subtype.ext (Prod.ext (congrArg (fun p => p.1.val) h) (congrArg (fun p => p.2.val) h))

instance edgeFinite (n d : ℕ) : Finite (Edge n d) :=
  Finite.of_equiv _ (edgeOrientation n d)

/-- The full edge set of the source graph, with no degree or orientation constraint. -/
def GraphEdge (n : ℕ) := {z : Sym2 (List Bool) // ∃ x y, x∈hosts n ∧
    y∈literalNeighbors n x ∧ Sym2.mk (x,y)=z}

def magnitude (n : ℕ) : Sym2 (List Bool) → ℕ :=
  Sym2.lift ⟨imbalance n,fun a b => by simp [imbalance,Nat.add_comm]⟩

private def indexed {n : ℕ} (e : GraphEdge n) : Edge n (magnitude n e.val) :=
  ⟨e.val, by obtain ⟨z,x,y,hx,hy,rfl⟩ := e; exact ⟨x,y,hx,hy,rfl,rfl⟩⟩

theorem magnitude_le {n : ℕ} (e : GraphEdge n) : magnitude n e.val ≤ 3 := by
  by_contra! h
  exact (no_large_edges h).false (indexed e)

private def allToClasses (n : ℕ) :
    GraphEdge n ≃ (i : Fin 4) × Edge n i.val where
  toFun e := ⟨⟨magnitude n e.val,Nat.lt_succ_of_le (magnitude_le e)⟩,indexed e⟩
  invFun p := ⟨p.2.val,by obtain ⟨i,z,x,y,hx,hy,_,hz⟩ := p; exact ⟨x,y,hx,hy,hz⟩⟩
  left_inv _ := rfl
  right_inv p := by
    obtain ⟨⟨i,hi⟩,z,x,y,hx,hy,h,rfl⟩ := p
    change imbalance n x y = i at h
    subst i
    rfl

instance graphEdgeFinite (n : ℕ) : Finite (GraphEdge n) :=
  Finite.of_equiv _ (allToClasses n).symm

instance graphEdgeFintype (n : ℕ) : Fintype (GraphEdge n) := Fintype.ofFinite _
instance edgeFintype (n d : ℕ) : Fintype (Edge n d) := Fintype.ofFinite _

theorem sumByMagnitude {R : Type} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ∑ e : GraphEdge n, f (magnitude n e.val) =
    ∑ i : Fin 4, Nat.card (Edge n i.val) • f i.val := by
  classical
  calc
    _ = ∑ s : (i : Fin 4) × Edge n i.val, f s.1.val :=
      (allToClasses n).sum_comp (fun s => f s.1.val)
    _ = _ := by rw [Fintype.sum_sigma]; simp [Nat.card_eq_fintype_card]

/-- The published edge-irregularity polynomial, formed by summing one
monomial for each actual unordered Hamming edge. -/
def graphPolynomial (n : ℕ) : Polynomial ℚ :=
  ∑ e : GraphEdge n, Polynomial.X^(magnitude n e.val)

/-- Albertson's absolute degree-difference sum. -/
def albertson (n : ℕ) : ℚ :=
  ∑ e : GraphEdge n, (magnitude n e.val : ℚ)

end
end FibRun.IrregularSeries
