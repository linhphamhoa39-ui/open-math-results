import FibRun.IrregularEncoding
import Mathlib.Data.Sym.Sym2

namespace FibRun.IrregularSeries
open RunCount IrregularDegree

noncomputable section

/-- Literal vertices and their total degrees in dimension n. -/
theorem host_iff {n : ℕ} {w : List Bool} :
    w ∈ hosts n ↔ w.length=n ∧ Padded (w++[false,false]) := by
  classical
  simp [hosts,mem_allWords]

def graphDegree (n : ℕ) (w : List Bool) := (literalNeighbors n w).card

def imbalance (n : ℕ) (x y : List Bool) := (graphDegree n x - graphDegree n y) + (graphDegree n y - graphDegree n x)

/-- Each undirected edge is one unordered pair, even if its two endpoints have equal degree. -/
def Edge (n d : ℕ) := {z : Sym2 (List Bool) // ∃ x y,
    x ∈ hosts n ∧ y ∈ literalNeighbors n x ∧ imbalance n x y=d ∧ Sym2.mk (x,y)=z}

/-- Orient a single changed bit from one to zero. -/
def Oriented (n d : ℕ) := {p : List Bool × List Bool //
    p.1 ∈ hosts n ∧ p.2 ∈ literalNeighbors n p.1 ∧
    p.2.count true < p.1.count true ∧ imbalance n p.1 p.2=d}

private theorem mismatch_comm (x y : List Bool) : mismatches x y=mismatches y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => rfl
    | cons b ys => rw [mismatches,mismatches,ih ys]; simp [eq_comm]

private theorem weight_ne {x y : List Bool} (h : AdjIn x y) : x.count true ≠ y.count true := by
  induction h with
  | head b w => cases b <;> simp
  | tail b _ ih => cases b <;> simpa using ih

theorem neighbor_iff {x y : List Bool} {n : ℕ} :
    y ∈ literalNeighbors n x ↔ y ∈ hosts n ∧ mismatches x y = 1 := by
  simp [literalNeighbors]

private def eraseDirection {n d : ℕ} (w : Oriented n d) : Edge n d :=
  ⟨Sym2.mk w.val,w.val.1,w.val.2,w.property.1,w.property.2.1,w.property.2.2.2,rfl⟩

noncomputable def edgeOrientation (n d : ℕ) : Oriented n d ≃ Edge n d := by
  apply Equiv.ofBijective eraseDirection
  constructor
  · rintro ⟨⟨a,b⟩,ha⟩ ⟨⟨c,e⟩,hc⟩ he
    have heq : Sym2.mk (a,b) = Sym2.mk (c,e) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact False.elim ((Nat.lt_asymm ha.2.2.1) hc.2.2.1)
  · rintro ⟨_,x,y,hx,hy,hi,rfl⟩
    obtain ⟨hvy,hm⟩ := neighbor_iff.mp hy
    have ha := (adjIn_iff_one ((host_iff.mp hx).1.trans (host_iff.mp hvy).1.symm)).mpr hm
    rcases lt_or_gt_of_ne (weight_ne ha) with h | h
    · have hyx : x ∈ literalNeighbors n y := neighbor_iff.mpr ⟨hx,(mismatch_comm y x).trans hm⟩
      have hrev : imbalance n y x = d := by simpa [imbalance,Nat.add_comm] using hi
      exact ⟨⟨(y,x),hvy,hyx,h,hrev⟩,Subtype.ext Sym2.eq_swap⟩
    · exact ⟨⟨(x,y),hx,hy,h,hi⟩,rfl⟩

end
end FibRun.IrregularSeries
