import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Tactic

namespace FibRun.Hamilton.Incidence

variable {α : Type*} [DecidableEq α] [Fintype α]

omit [DecidableEq α] [Fintype α] in
private theorem pair_of_two {l : List α} (h : l.length=2) : ∃ a b, l=[a,b] := by
  rcases l with _ | ⟨a,l⟩
  · simp at h
  rcases l with _ | ⟨b,l⟩
  · simp at h
  have hl : l=[] := List.length_eq_zero_iff.mp (by simpa using h)
  exact ⟨a,b,by rw [hl]⟩

/-- Traversing undirected edge occurrences from either end gives symmetric
multiplicities, even when two candidate edges have the same endpoints. -/
def neighbors (v : α) : List (α × α) → List α
  | [] => []
  | (a,b)::es => (if a=v then [b] else []) ++ (if b=v then [a] else []) ++ neighbors v es

omit [Fintype α] in
theorem count_symm (edges : List (α × α)) (u v : α) :
    (neighbors u edges).count v = (neighbors v edges).count u := by
  induction edges with
  | nil => rfl
  | cons pair es ih =>
    obtain ⟨a,b⟩ := pair
    simp only [neighbors,List.count_append,ih]
    split_ifs <;> simp_all [eq_comm]

/-- Equality of every component-constant two-coloring is a convenient
connectivity criterion for the contracted cut diagram. -/
def Monochrome (N : α → List α) := ∀ f : α → Bool,
    (∀ v, ∀ w ∈ N v, f v=f w) → ∀ v w, f v=f w

private theorem distinct_pair {N : α → List α} (size : ∀ v, (N v).length=2)
    (symm : ∀ a b, (N a).count b = (N b).count a) (mono : Monochrome N)
    (three : 3≤Fintype.card α) {v a b : α} (h : N v=[a,b]) : a≠b := by
  classical
  rintro rfl
  obtain ⟨u,w,hw⟩ := pair_of_two (size a)
  have hc := symm a v
  rw [hw,h] at hc
  have hav : u=v ∧ w=v := by
    by_cases e : u=v <;> by_cases e' : w=v <;> simp [List.count_cons,e,e',eq_comm] at hc ⊢
  obtain ⟨eu,ew⟩ := hav
  subst u; subst w
  let mark : α → Bool := fun z => decide (z=v ∨ z=a)
  have closed (s t : α) (ht : t∈N s) (hs : s=v ∨ s=a) : t=v ∨ t=a := by
    rcases hs with hs|hs
    · rw [hs,h] at ht; exact Or.inr (by simpa using ht)
    · rw [hs,hw] at ht; exact Or.inl (by simpa using ht)
  have hm : ∀ s, ∀ t ∈ N s, mark s=mark t := by
    intro s t ht
    have hs' : s∈N t := List.count_pos_iff.mp (by rw [←symm]; exact List.count_pos_iff.mpr ht)
    change decide _ = decide _
    exact decide_eq_decide.mpr ⟨closed s t ht,closed t s hs'⟩
  have hall (t : α) : t=v ∨ t=a := by simpa [mark] using (mono mark hm t v)
  have hAll : (Finset.univ : Finset α) ⊆ {v,a} := fun t _ => by simpa using hall t
  have hh := Finset.card_le_card hAll
  have le : ({v,a} : Finset α).card≤2 := Finset.card_le_two
  simp at hh; omega

/-- Two incidences at every vertex and a single connected component yield a
genuine Hamilton cycle in any simple host on at least three vertices. -/
theorem hamiltonian_of_incidences (G : SimpleGraph α) (N : α → List α)
    (size : ∀ v, (N v).length=2)
    (symm : ∀ a b, (N a).count b = (N b).count a)
    (mono : Monochrome N) (three : 3≤Fintype.card α)
    (sub : ∀ v, ∀ w ∈ N v, G.Adj v w) : G.IsHamiltonian := by
  classical
  let H : SimpleGraph α := {
    Adj := fun v w => w∈N v
    symm := by intro v w h; apply List.count_pos_iff.mp; rw [←symm]; exact List.count_pos_iff.mpr h
    loopless := by intro v hv; exact G.loopless v (sub _ _ hv) }
  have hcycles : H.IsCycles := by
    intro v _
    obtain ⟨a,b,h⟩ := pair_of_two (size v)
    have s : H.neighborSet v = {a,b} := by ext x; change x∈N v ↔ _; simp [h]
    rw [s,Set.ncard_pair (distinct_pair size symm mono three h)]
  have conn (v w : α) : H.Reachable v w := by
    let f := fun x => decide (H.Reachable v x)
    have hc (s : α) (t : α) (h : t∈N s) : f s=f t := by
      have e := (show H.Adj s t from h).reachable
      simp [f,show H.Reachable v s ↔ H.Reachable v t from ⟨(·.trans e),(·.trans e.symm)⟩]
    have h : H.Reachable v w ↔ H.Reachable v v := by simpa [f] using (mono f hc w v)
    exact h.mpr .rfl
  have hex : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hex
  let c := H.connectedComponentMk v
  have hv : ∀ w, w∈c.supp := by intro w; exact (SimpleGraph.ConnectedComponent.eq.mpr (conn w v))
  obtain ⟨a,b,hh⟩ := pair_of_two (size v)
  obtain ⟨p,hp,cover⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp (hv v)
    ⟨a,by change a∈N v; rw [hh]; simp⟩
  apply SimpleGraph.IsHamiltonian.mono (show H≤G from sub)
  intro _
  refine ⟨v,p,SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one.mpr ⟨hp,?_⟩⟩
  intro w
  have hm : w∈p.support := p.mem_verts_toSubgraph.mp (cover.symm ▸ hv w)
  have htail : w∈p.support.tail := by
    by_cases he : w=v
    · subst w
      rw [←p.support_tail hp.not_nil]
      exact p.tail.end_mem_support
    · rw [p.support_eq_cons] at hm
      exact (List.mem_cons.mp hm).resolve_left he
  exact le_antisymm ((List.nodup_iff_count_le_one.mp hp.support_nodup) w)
    (List.count_pos_iff.mpr htail)

end FibRun.Hamilton.Incidence
