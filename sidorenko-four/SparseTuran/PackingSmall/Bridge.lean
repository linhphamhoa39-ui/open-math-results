import SparseTuran.PackingSmall.Shape
import SparseTuran.Transversal

namespace SparseTuran.PackingSmall

open Finset

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem meets_iff_hits (E : Family V) (U : Finset V) : Meets E U ↔ Hits E U := by
  simp only [Meets, Hits, and_comm]

/-- For the two-cubic-row shape, a transversal of the actual residual components
and restored triples has the same budget as an optimum in the residual graph.
The family $J$ consists of the other doubled triangles. -/
theorem mixed_star_hits {B : Type*} [DecidableEq B]
    (Q Θ J : Family V) (A A' C D G : Finset V) (pairClass : V → B)
    {n t j : ℕ} (order : 2 ≤ n) (tight : 12*t = 3*n + 2*Q.card)
    (q : V) (hq : q ∈ A) (r : V) (hr : r ∈ A')
    (dq : (pencil Q q).card = 3) (dr : (pencil Q r).card = 3)
    (common : (pencil Q q ∩ pencil Q r).card = 1)
    (hy : ∃ T, Hits (deletePair Q q r) T ∧
      12*T.card ≤ 3*(n-2) + 2*(deletePair Q q r).card)
    (hc : C.Nonempty) (hd : D.card = 3) (cG : C ⊆ G) (dG : D ⊆ G)
    (double : ∀ b, (D.filter (fun y => pairClass y = b)).card ≤ 2)
    (theta : ∀ e ∈ Θ, ∃ b, ∀ v ∈ G, v ∈ e ↔ pairClass v ≠ b)
    (rest : ∃ T, Hits J T ∧ T.card ≤ j) :
    ∃ T, Hits (Q ∪ Θ ∪ {A,A',C,D} ∪ J) T ∧ T.card ≤ t + 2 + j := by
  obtain ⟨Y,hY,hybudget⟩ := hy
  obtain ⟨U,hU,uSize,qu,ru⟩ := compatible_pair Q q r order tight dq dr common
    ⟨Y,(meets_iff_hits _ _).mpr hY,hybudget⟩
  obtain ⟨x,hx,y,hy,ne⟩ := triangle_pair C D pairClass hc hd double
  have hit : Meets Θ {x,y} := by
    intro e he
    obtain ⟨b,hb⟩ := theta e he
    by_cases hn : pairClass x = b
    · refine ⟨y,by simp,(hb y (dG hy)).mpr ?_⟩
      intro h
      exact ne (hn.trans h.symm)
    · exact ⟨x,by simp,(hb x (cG hx)).mpr hn⟩
  obtain ⟨hlocal,budget⟩ := glue_pair Q Θ U {x,y} A A' C D hU hit
    ⟨q,qu,hq⟩ ⟨r,ru,hr⟩ ⟨x,by simp,hx⟩ ⟨y,by simp,hy⟩
  obtain ⟨Z,hZ,zSize⟩ := rest
  refine ⟨(U ∪ {x,y}) ∪ Z,?_,?_⟩
  · intro e he
    rcases mem_union.mp he with h|h
    · obtain ⟨v,hv,hve⟩ := hlocal e h
      exact ⟨v,hve,mem_union_left _ hv⟩
    · obtain ⟨v,hve,hv⟩ := hZ e h
      exact ⟨v,hve,mem_union_right _ hv⟩
  · have cardU := card_union_le (U ∪ {x,y}) Z
    have pair := card_insert_le x ({y} : Finset V)
    rw [card_singleton] at pair
    omega

end SparseTuran.PackingSmall
