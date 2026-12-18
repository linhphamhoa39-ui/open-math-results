import SparseTuran.Hypergraph

/-! The recursively constructed exceptions in Henning–Yeo, Definition 1.
The operations use ambient vertex labels, so an embedded copy is described by
its actual vertices and edges. -/

namespace SparseTuran.HY

open Finset

variable {V : Type*} [DecidableEq V]

/-- The starting hypergraph consists of one edge on its two points. -/
def Atom (H : Hypergraph V) : Prop :=
  ∃ e : Finset V, e.card = 2 ∧ H.vertices = e ∧ H.edges = {e}

/-- Steps (B) and (C) split an edge of size two or three. -/
structure Fork (P H : Hypergraph V) (e : Finset V) (x y : V) : Prop where
  member : e ∈ P.edges
  size : e.card = 2 ∨ e.card = 3
  left_new : x ∉ P.vertices
  right_new : y ∉ P.vertices
  distinct : x ≠ y
  vertices : H.vertices = insert x (insert y P.vertices)
  edges : H.edges = insert {x,y} (insert (insert x e) (insert (insert y e) (P.edges.erase e)))

/-- Step (D) joins disjoint input graphs along two designated two-edges. -/
structure Join (P Q H : Hypergraph V) (e f : Finset V) (x : V) : Prop where
  apart : Disjoint P.vertices Q.vertices
  left_mem : e ∈ P.edges
  right_mem : f ∈ Q.edges
  left_size : e.card = 2
  right_size : f.card = 2
  fresh : x ∉ P.vertices ∪ Q.vertices
  vertices : H.vertices = insert x (P.vertices ∪ Q.vertices)
  edges : H.edges = insert (e ∪ f) (insert (insert x e) (insert (insert x f)
    (P.edges.erase e ∪ Q.edges.erase f)))

/-- Henning–Yeo's family of bad hypergraphs. -/
inductive Bad : Hypergraph V → Prop
  | atom {H} : Atom H → Bad H
  | fork {P H e x y} : Bad P → Fork P H e x y → Bad H
  | join {P Q H e f x} : Bad P → Bad Q → Join P Q H e f x → Bad H

/-- The two- and three-edges are the only ones counted here. -/
def Short (H : Hypergraph V) (k : ℕ) : Family V := H.edges.filter (·.card = k)

/-- Joining two atoms produces the five-point configuration with two three-edges. -/
def JoinedAtoms (H : Hypergraph V) : Prop :=
  ∃ (P Q : Hypergraph V) (e f : Finset V) (x : V), Atom P ∧ Atom Q ∧ Join P Q H e f x

private lemma join_facts {P Q H : Hypergraph V} {e f : Finset V} {x : V}
    (h : Join P Q H e f x) :
    x ∉ e ∧ x ∉ f ∧ Disjoint e f ∧ e ≠ f ∧
    insert x e ∈ Short H 3 ∧ insert x f ∈ Short H 3 ∧ insert x e ≠ insert x f := by
  have he := P.contained e h.left_mem
  have hf := Q.contained f h.right_mem
  have hx : x ∉ e := fun a => h.fresh (mem_union_left _ (he a))
  have hy : x ∉ f := fun a => h.fresh (mem_union_right _ (hf a))
  have hd := h.apart.mono he hf
  have hn : e ≠ f := by
    intro eq
    have hempty : f = ∅ := disjoint_self.mp (eq ▸ hd : Disjoint f f)
    have := h.right_size
    simp_all
  refine ⟨hx,hy,hd,hn,?_,?_,?_⟩
  · simp [Short,h.edges,hx,h.left_size]
  · simp [Short,h.edges,hy,h.right_size]
  · intro hh
    have hh' := congrArg (fun s : Finset V => s.erase x) hh
    simp [hx,hy,hn] at hh'

private lemma join_three_lower {P Q H : Hypergraph V} {e f : Finset V} {x : V}
    (h : Join P Q H e f x) : 2 ≤ (Short H 3).card := by
  obtain ⟨_,_,_,_,ha,hb,hab⟩ := join_facts h
  have sub : {insert x e, insert x f} ⊆ Short H 3 := by
    intro a ha'
    simp only [mem_insert,mem_singleton] at ha'
    rcases ha' with rfl|rfl
    · exact ha
    · exact hb
  simpa [hab] using card_le_card sub

omit [DecidableEq V] in
private lemma atom_has_two {H : Hypergraph V} (h : Atom H) : (Short H 2).Nonempty := by
  obtain ⟨e,he,_,hE⟩ := h
  exact ⟨e,by simp [Short,hE,he]⟩

private lemma fork_has_two {P H : Hypergraph V} {e : Finset V} {x y : V}
    (h : Fork P H e x y) : (Short H 2).Nonempty := by
  exact ⟨{x,y},by simp [Short,h.edges,h.distinct]⟩

/-- A bad graph with no two-edge contains at least two distinct three-edges. -/
theorem Bad.two_triples {H : Hypergraph V} (h : Bad H) (h2 : Short H 2 = ∅) :
    2 ≤ (Short H 3).card := by
  cases h with
  | atom ha => simpa [h2] using atom_has_two ha
  | fork _ hf => simpa [h2] using fork_has_two hf
  | join _ _ hj => exact join_three_lower hj

private lemma Fork.keep {P H : Hypergraph V} {e g : Finset V} {x y : V}
    (h : Fork P H e x y) (hg : g ∈ P.edges) (hne : g ≠ e) : g ∈ H.edges := by
  rw [h.edges]
  exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hne,hg⟩)))

private lemma Join.keep {P Q H : Hypergraph V} {e f g : Finset V} {x : V}
    (h : Join P Q H e f x) (hg : g ∈ P.edges.erase e ∪ Q.edges.erase f) : g ∈ H.edges := by
  rw [h.edges]
  exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hg))

private lemma two_fill {C : Type*} [DecidableEq C] {F : Finset C} {a b : C}
    (ha : a ∈ F) (hb : b ∈ F) (hn : a ≠ b) (hc : F.card ≤ 2) : F = {a,b} := by
  apply Eq.symm
  apply eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
  simpa [hn] using hc

/-- A bad graph whose only short edge is one two-edge is the initial atom. -/
theorem Bad.atom_of_single_two {H : Hypergraph V} (h : Bad H)
    (h2 : (Short H 2).card ≤ 1) (h3 : Short H 3 = ∅) : Atom H := by
  cases h with
  | atom h => exact h
  | join hP hQ op => have hc := join_three_lower op; simp [h3] at hc
  | @fork P H e x y hp op =>
    have hx : x ∉ e := fun hv => op.left_new (P.contained e op.member hv)
    have pairMem : {x,y} ∈ Short H 2 := by simp [Short,op.edges,op.distinct]
    have only : Short H 2 = {{x,y}} := Eq.symm (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr pairMem) (by simpa using h2))
    rcases op.size with he|he
    · have bad : insert x e ∈ Short H 3 := by simp [Short,op.edges,hx,he]
      simp [h3] at bad
    · have emptyP : Short P 2 = ∅ := by
        apply eq_empty_of_forall_not_mem
        intro g hg
        obtain ⟨hm,hs⟩ := mem_filter.mp hg
        have ne : g ≠ e := by intro eq; simp_all
        have ih : g ∈ Short H 2 := mem_filter.mpr ⟨op.keep hm ne,hs⟩
        rw [only,mem_singleton] at ih
        apply op.left_new
        apply P.contained _ hm
        simp [ih]
      have small : Short P 3 ⊆ {e} := by
        intro g hg
        obtain ⟨hm,hs⟩ := mem_filter.mp hg
        by_cases hn : g = e
        · simp [hn]
        · have ih : g ∈ Short H 3 := mem_filter.mpr ⟨op.keep hm hn,hs⟩
          simp [h3] at ih
      have lb := hp.two_triples emptyP
      have ub := card_le_card small
      simp at ub
      omega

/-- With no two-edges and at most two three-edges there is only one exception. -/
theorem Bad.joined_atoms_of_two_triples {H : Hypergraph V} (h : Bad H)
    (h2 : Short H 2 = ∅) (h3 : (Short H 3).card ≤ 2) : JoinedAtoms H := by
  cases h with
  | atom ha => simpa [h2] using atom_has_two ha
  | fork _ hf => simpa [h2] using fork_has_two hf
  | @join P Q H e f x hP hQ op =>
    obtain ⟨_,_,_,_,ha,hb,hab⟩ := join_facts op
    have only := two_fill ha hb hab h3
    have hxh : x ∉ P.vertices ∧ x ∉ Q.vertices := by simpa using op.fresh
    have test (G : Hypergraph V) (d : Finset V) (size : d.card = 2)
        (fresh : x ∉ G.vertices) (hg : Bad G)
        (retain : ∀ z ∈ G.edges, z ≠ d → z ∈ H.edges) : Atom G := by
      apply hg.atom_of_single_two
      · have sub : Short G 2 ⊆ {d} := by
          intro z hz
          obtain ⟨hm,hs⟩ := mem_filter.mp hz
          by_cases hn : z = d
          · simp [hn]
          · have ih : z ∈ Short H 2 := mem_filter.mpr ⟨retain z hm hn,hs⟩
            simp [h2] at ih
        simpa using card_le_card sub
      · apply eq_empty_of_forall_not_mem
        intro z hz
        obtain ⟨hm,hs⟩ := mem_filter.mp hz
        have hne : z ≠ d := by intro eq; simp_all
        have ih : z ∈ Short H 3 := mem_filter.mpr ⟨retain z hm hne,hs⟩
        rw [only] at ih
        simp only [mem_insert,mem_singleton] at ih
        exact fresh (G.contained z hm (by rcases ih with rfl|rfl <;> simp))
    exact ⟨P,Q,e,f,x,
      test P e op.left_size hxh.1 hP (fun _ hm hn => op.keep (mem_union_left _ (mem_erase.mpr ⟨hn,hm⟩))),
      test Q f op.right_size hxh.2 hQ (fun _ hm hn => op.keep (mem_union_right _ (mem_erase.mpr ⟨hn,hm⟩))),op⟩

/-- The two short edges of a joined atom pair meet in its new point. -/
theorem JoinedAtoms.shape {H : Hypergraph V} (h : JoinedAtoms H) :
    ∃ (e f : Finset V) (x : V), e.card = 2 ∧ f.card = 2 ∧ Disjoint e f ∧
      x ∉ e ∪ f ∧ H.vertices = insert x (e ∪ f) ∧
      H.edges = {e ∪ f, insert x e, insert x f} := by
  obtain ⟨P,Q,e,f,x,⟨pe,_,pV,pE⟩,⟨qe,_,qV,qE⟩,op⟩ := h
  have ep : e = pe := by simpa [pE] using op.left_mem
  have fq : f = qe := by simpa [qE] using op.right_mem
  rw [← ep] at pV pE
  rw [← fq] at qV qE
  refine ⟨e,f,x,op.left_size,op.right_size,?_,?_,?_,?_⟩
  · simpa [pV,qV] using op.apart
  · simpa [pV,qV] using op.fresh
  · simpa [pV,qV] using op.vertices
  · simpa [pE,qE] using op.edges

end SparseTuran.HY
