import SparseTuran.HY.BadWeight

namespace SparseTuran.HY

open Finset
variable {V : Type*} [DecidableEq V]

/-- Points used by the selected edges, counted once. -/
def support (F : Family V) : Finset V := F.biUnion id

/-- Outside edges touching at least one point of the selected edges. -/
def boundary (H : Hypergraph V) (F : Family V) : Family V :=
  (H.edges \ F).filter fun e => ¬ Disjoint e (support F)

/-- Embedded bad subgraphs with exactly `i` touching outside edges. -/
noncomputable def blocks (H : Hypergraph V) (i : ℕ) : Finset (Family V) := by
  classical
  exact H.edges.powerset.filter fun F =>
    (∃ B : Hypergraph V, Bad B ∧ B.edges = F ∧ B.vertices = support F) ∧ (boundary H F).card = i

lemma mem_blocks {H : Hypergraph V} {i : ℕ} {F : Family V} : F ∈ blocks H i ↔
    F ⊆ H.edges ∧ (∃ B : Hypergraph V, Bad B ∧ B.edges = F ∧ B.vertices = support F) ∧
      (boundary H F).card = i := by classical simp [blocks]

/-- The number of isolated bad subgraphs in the graph. -/
noncomputable def b0 (H : Hypergraph V) : ℕ := (blocks H 0).card

/-- Collections of vertex-disjoint bad subgraphs of a given boundary size. -/
noncomputable def packings (H : Hypergraph V) (i : ℕ) : Finset (Finset (Family V)) := by
  classical
  exact (blocks H i).powerset.filter fun M =>
    ∀ F ∈ M, ∀ G ∈ M, F ≠ G → Disjoint (support F) (support G)

lemma mem_packings {H : Hypergraph V} {i : ℕ} {M : Finset (Family V)} : M ∈ packings H i ↔
    M ⊆ blocks H i ∧ ∀ F ∈ M, ∀ G ∈ M, F ≠ G → Disjoint (support F) (support G) := by
  classical simp [packings]

/-- Largest number of disjoint bad subgraphs each with one touching outside edge. -/
noncomputable def b1 (H : Hypergraph V) : ℕ := (packings H 1).sup Finset.card

/-- The full Henning–Yeo potential. -/
noncomputable def phi (H : Hypergraph V) : ℕ := weight H + 2 * b0 H + b1 H

omit [DecidableEq V] in
private lemma short_mono {B H : Hypergraph V} (sub : B.edges ⊆ H.edges) (k : ℕ) :
    Short B k ⊆ Short H k := filter_subset_filter _ sub

lemma empty_blocks_of_few_triples {H : Hypergraph V} (h2 : Short H 2 = ∅)
    (h3 : (Short H 3).card ≤ 1) (i : ℕ) : blocks H i = ∅ := by
  apply eq_empty_of_forall_not_mem
  intro F hF
  obtain ⟨sub,⟨B,hB,rfl,_⟩,_⟩ := mem_blocks.mp hF
  have sub2 := short_mono sub 2
  rw [h2] at sub2
  have lb := hB.two_triples (subset_empty.mp sub2)
  have ub := (card_le_card (short_mono sub 3)).trans h3
  omega

lemma no_corrections_of_few_triples {H : Hypergraph V} (h2 : Short H 2 = ∅)
    (h3 : (Short H 3).card ≤ 1) : b0 H = 0 ∧ b1 H = 0 := by
  constructor
  · simp [b0,empty_blocks_of_few_triples h2 h3]
  · apply Nat.le_zero.mp
    apply Finset.sup_le
    intro M hM
    have hsub := (mem_packings.mp hM).1
    rw [empty_blocks_of_few_triples h2 h3 1] at hsub
    simp [subset_empty.mp hsub]

/-- When precisely two triples are available, an embedded bad graph contains
both. In particular distinct bad blocks cannot be packed together. -/
lemma bad_uses_triples {B H : Hypergraph V} (hB : Bad B) (sub : B.edges ⊆ H.edges)
    (h2 : Short H 2 = ∅) (h3 : (Short H 3).card ≤ 2) :
    Short B 3 = Short H 3 ∧ JoinedAtoms B := by
  have sub2 := short_mono sub 2
  rw [h2] at sub2
  have b2 := subset_empty.mp sub2
  have lb := hB.two_triples b2
  exact ⟨eq_of_subset_of_card_le (short_mono sub 3) (h3.trans lb),
    hB.joined_atoms_of_two_triples b2 ((card_le_card (short_mono sub 3)).trans h3)⟩

lemma b1_le_one_of_two_triples {H : Hypergraph V} (h2 : Short H 2 = ∅)
    (h3 : (Short H 3).card ≤ 2) : b1 H ≤ 1 := by
  apply Finset.sup_le
  intro M hM
  obtain ⟨hsub,hdis⟩ := mem_packings.mp hM
  apply card_le_one.mpr
  intro F hf G hg
  by_contra hne
  have dis := hdis F hf G hg hne
  obtain ⟨fs,⟨B,hB,hbe,_⟩,_⟩ := mem_blocks.mp (hsub hf)
  obtain ⟨gs,⟨C,hC,hce,_⟩,_⟩ := mem_blocks.mp (hsub hg)
  have hbs : B.edges ⊆ H.edges := hbe ▸ fs
  have hcs : C.edges ⊆ H.edges := hce ▸ gs
  have eqB := (bad_uses_triples hB hbs h2 h3).1
  have eqC := (bad_uses_triples hC hcs h2 h3).1
  have b2 : Short B 2 = ∅ := subset_empty.mp (h2 ▸ short_mono hbs 2)
  have pos := hB.two_triples b2
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (Short B 3).card by omega)
  have heC : e ∈ Short C 3 := eqC ▸ eqB ▸ he
  obtain ⟨x,hx⟩ := B.nonempty e (mem_filter.mp he).1
  apply disjoint_left.mp dis (mem_biUnion.mpr ⟨e,hbe ▸ (mem_filter.mp he).1,hx⟩)
  exact mem_biUnion.mpr ⟨e,hce ▸ (mem_filter.mp heC).1,hx⟩

end SparseTuran.HY
