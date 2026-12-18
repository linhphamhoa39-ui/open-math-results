import SparseTuran.Matching.Hypergraph
import SparseTuran.Matching.Pocket

namespace SparseTuran.Matching

open Finset

variable {V : Type*} [DecidableEq V]

/-- The two equality components, expressed as actual set families on the
same carrier as the original hypergraph. -/
inductive CMModel : Family V → Prop
  | singleton (e : Finset V) (four : e.card = 4) : CMModel {e}
  | triangle (X Y Z : Finset V) (sx : X.card = 2) (sy : Y.card = 2) (sz : Z.card = 2)
      (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z) :
      CMModel {X ∪ Y,X ∪ Z,Y ∪ Z}

structure IsolatedModel (H : Hypergraph V) (D : Family V) : Prop where
  model : CMModel D
  sub : D ⊆ H.edges
  separated : ∀ e ∈ H.edges, e ∉ D → Disjoint e (D.biUnion id)

/-- Three four-edges in which every used vertex appears twice form a doubled
triangle. The three two-point classes are their pairwise intersections. -/
theorem triangle_of_twice (D : Family V) (three : D.card = 3) (size : Uniform D 4)
    (twice : ∀ e ∈ D, ∀ v ∈ e, (incident D v).card = 2) : CMModel D := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp three
  let D : Family V := {a,b,c}
  have ha : a ∈ D := by simp [D]
  have hb : b ∈ D := by simp [D]
  have hc : c ∈ D := by simp [D]
  have never (v : V) (x : v ∈ a) (y : v ∈ b) (z : v ∈ c) : False := by
    have e := twice a ha v x
    have all : incident D v = D := by ext t; simp [D,incident]; aesop
    change (incident D v).card = 2 at e
    rw [all] at e
    change ({a,b,c} : Family V).card = 2 at e
    omega
  have next (e : Finset V) (he : e ∈ D) (v : V) (hv : v ∈ e) :
      ∃ f ∈ D, f ≠ e ∧ v ∈ f := by
    have sc := twice e he v hv
    obtain ⟨f,ne,eq⟩ := other_corner (s := incident D v) sc (mem_filter.mpr ⟨he,hv⟩)
    have fIn : f ∈ incident D v := by simp [eq]
    exact ⟨f,(mem_filter.mp fIn).1,ne,(mem_filter.mp fIn).2⟩
  let X := a ∩ b
  let Y := a ∩ c
  let Z := b ∩ c
  have ea : a = X ∪ Y := by
    ext v
    change _ ↔ v ∈ a ∩ b ∪ (a ∩ c)
    simp only [mem_union,mem_inter]
    constructor
    · intro hv
      obtain ⟨f,hf,ne,hit⟩ := next a ha v hv
      simp only [D,mem_insert,mem_singleton] at hf
      rcases hf with rfl|rfl|rfl
      · exact (ne rfl).elim
      · exact Or.inl ⟨hv,hit⟩
      · exact Or.inr ⟨hv,hit⟩
    · tauto
  have eb : b = X ∪ Z := by
    ext v
    change _ ↔ v ∈ a ∩ b ∪ (b ∩ c)
    simp only [mem_union,mem_inter]
    constructor
    · intro hv
      obtain ⟨f,hf,ne,hit⟩ := next b hb v hv
      simp only [D,mem_insert,mem_singleton] at hf
      rcases hf with rfl|rfl|rfl
      · exact Or.inl ⟨hit,hv⟩
      · exact (ne rfl).elim
      · exact Or.inr ⟨hv,hit⟩
    · tauto
  have ec : c = Y ∪ Z := by
    ext v
    change _ ↔ v ∈ a ∩ c ∪ (b ∩ c)
    simp only [mem_union,mem_inter]
    constructor
    · intro hv
      obtain ⟨f,hf,ne,hit⟩ := next c hc v hv
      simp only [D,mem_insert,mem_singleton] at hf
      rcases hf with rfl|rfl|rfl
      · exact Or.inl ⟨hit,hv⟩
      · exact Or.inr ⟨hit,hv⟩
      · exact (ne rfl).elim
    · tauto
  have xy : Disjoint X Y := disjoint_left.mpr fun v hx hy =>
    never v (mem_inter.mp hx).1 (mem_inter.mp hx).2 (mem_inter.mp hy).2
  have xz : Disjoint X Z := disjoint_left.mpr fun v hx hz =>
    never v (mem_inter.mp hx).1 (mem_inter.mp hx).2 (mem_inter.mp hz).2
  have yz : Disjoint Y Z := disjoint_left.mpr fun v hy hz =>
    never v (mem_inter.mp hy).1 (mem_inter.mp hz).1 (mem_inter.mp hy).2
  have s₁ := size a ha
  have s₂ := size b hb
  have s₃ := size c hc
  rw [ea,card_union_of_disjoint xy] at s₁
  rw [eb,card_union_of_disjoint xz] at s₂
  rw [ec,card_union_of_disjoint yz] at s₃
  rw [ea,eb,ec]
  exact .triangle X Y Z (by omega) (by omega) (by omega) xy xz yz

end SparseTuran.Matching
