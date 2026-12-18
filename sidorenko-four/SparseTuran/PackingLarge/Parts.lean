import SparseTuran.PackingLarge.Lifting
import SparseTuran.PackingLarge.Counts
import SparseTuran.PackingLarge.VertexCapacity

namespace SparseTuran.PackingLarge

open Finset Matching LargeStructure
variable {V : Type*} [DecidableEq V]

structure Charts (B : Finset (Family V)) where
  parts : List (Fin 6 ↪ V)
  length : parts.length = B.card
  edges : chartEdges parts = B.biUnion id
  ground : chartGround parts = B.biUnion Matching.ground
  distinct : parts.Pairwise (fun f g => Disjoint (ambient f) (ambient g))
  origin : ∀ f ∈ parts, ∃ D ∈ B, Matching.ground D = ambient f

theorem chartGround_mem (x : V) (l : List (Fin 6 ↪ V)) :
    x ∈ chartGround l ↔ ∃ f ∈ l, x ∈ ambient f := by
  induction l with
  | nil => simp [chartGround]
  | cons f rest ih => simp [chartGround,ih]

theorem list_charts (B : Finset (Family V)) (models : ∀ D ∈ B, CMModel D ∧ D.card = 3)
    (apart : B.toSet.PairwiseDisjoint Matching.ground) : Nonempty (Charts B) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    exact ⟨⟨[],rfl,by simp [chartEdges],by simp [chartGround],by simp,by simp⟩⟩
  | @insert D B hD ih =>
    obtain ⟨tail⟩ := ih (fun E he => models E (mem_insert_of_mem he))
      (fun E he F hf ne => apart (mem_insert_of_mem he) (mem_insert_of_mem hf) ne)
    obtain ⟨f,range,edges⟩ := triangle_chart (models D (mem_insert_self ..)).1 (models D (mem_insert_self ..)).2
    refine ⟨⟨f :: tail.parts,by simp [tail.length,hD],?_,?_,?_,?_⟩⟩
    · simp [chartEdges,tail.edges,← edges]
    · simp [chartGround,tail.ground,← range]
    · rw [List.pairwise_cons]
      refine ⟨?_,tail.distinct⟩
      intro g hg
      obtain ⟨E,hE,r⟩ := tail.origin g hg
      rw [← range,← r]
      exact apart (mem_insert_self ..) (mem_insert_of_mem hE) (fun eq => hD (eq ▸ hE))
    · intro g hg
      rcases List.mem_cons.mp hg with rfl|ht
      · exact ⟨D,mem_insert_self ..,range⟩
      · obtain ⟨E,hE,r⟩ := tail.origin g ht
        exact ⟨E,mem_insert_of_mem hE,r⟩

theorem parts_packed (rows : Fin 4 → Finset V) (sz : ∀ i, (rows i).card ≤ 3)
    (l : List (Fin 6 ↪ V)) (dis : l.Pairwise (fun f g => Disjoint (ambient f) (ambient g)))
    (cap : ∀ f ∈ l, ∀ i, rowUse rows (f i) ≤ 2) :
    Packed (l.map (project · rows)) (rowCounts rows (chartGround l)) := by
  induction l with
  | nil =>
    have hz : rowCounts rows (chartGround []) = zero := by
      apply Four.ext_entry
      intro i
      simp only [rowCounts,entry_fromRows,chartGround,inter_empty,card_empty]
      fin_cases i <;> rfl
    rw [hz]
    exact .nil
  | cons f rest ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp dis
    have d : Disjoint (ambient f) (chartGround rest) := by
      apply disjoint_left.mpr
      intro x h1 h2
      obtain ⟨g,hg,hx⟩ := (chartGround_mem _ _).mp h2
      exact disjoint_left.mp (head g hg) h1 hx
    have cap0 := project_capacity rows f 0 (cap f (by simp))
      (by intro i h; simp at h)
    have hcount := counts_project (Or.inl rfl) f rows
    have hs := bounded_rowCounts rows sz (chartGround (f :: rest))
    rw [chartGround,rowCounts_union rows _ _ d,← hcount] at hs ⊢
    exact .cons _ (ih tail (fun g hg => cap g (List.mem_cons_of_mem _ hg)))
      (hcount.symm ▸ bounded_rowCounts rows sz (ambient f)) cap0 hs

end SparseTuran.PackingLarge
