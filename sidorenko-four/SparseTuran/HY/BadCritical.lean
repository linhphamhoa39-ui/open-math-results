import SparseTuran.HY.BadTransversal

namespace SparseTuran.HY

open Finset
variable {V : Type*} [DecidableEq V]

/-- Deleting any edge admits a transversal strictly smaller than the optimum
for the original hypergraph. -/
def Critical (H : Hypergraph V) : Prop := ∀ a ∈ H.edges, ∃ T : Finset V,
  (∀ d ∈ H.edges, d ≠ a → ∃ z ∈ d, z ∈ T) ∧ T.card < H.τ

private lemma to_insert {g T : Finset V} {x : V} (h : ∃ z ∈ g, z ∈ T) :
    ∃ z ∈ g, z ∈ insert x T := by
  obtain ⟨z,ha,hb⟩ := h
  exact ⟨z,ha,mem_insert_of_mem hb⟩

private lemma to_union_left {g T : Finset V} (U : Finset V) (h : ∃ z ∈ g, z ∈ T) :
    ∃ z ∈ g, z ∈ T ∪ U := by
  obtain ⟨z,ha,hb⟩ := h
  exact ⟨z,ha,mem_union_left _ hb⟩

private lemma to_union_right {g U : Finset V} (T : Finset V) (h : ∃ z ∈ g, z ∈ U) :
    ∃ z ∈ g, z ∈ T ∪ U := by
  obtain ⟨z,ha,hb⟩ := h
  exact ⟨z,ha,mem_union_right _ hb⟩

omit [DecidableEq V] in
private lemma up_edge {g f T : Finset V} (gf : g ⊆ f) (h : ∃ z ∈ g, z ∈ T) :
    ∃ z ∈ f, z ∈ T := by
  obtain ⟨z,ha,hb⟩ := h
  exact ⟨z,gf ha,hb⟩

private lemma Atom.critical {H : Hypergraph V} (h : Atom H) : Critical H := by
  have ht := h.tau
  obtain ⟨e,_,_,he⟩ := h
  intro g hg
  have hg' : g = e := by simpa [he] using hg
  refine ⟨∅,?_, by simp [ht]⟩
  intro d hd hne
  exact (hne (by simpa [he,hg'] using hd)).elim

private lemma Fork.critical {P H : Hypergraph V} {e : Finset V} {x y : V}
    (op : Fork P H e x y) (crit : Critical P) : Critical H := by
  intro a ha
  rw [op.edges] at ha
  simp only [mem_insert,mem_erase] at ha
  rcases ha with rfl|rfl|rfl|⟨ne,ha⟩
  · obtain ⟨T,_,hT,ht⟩ := P.optimal
    refine ⟨T,?_,by rw [ht,op.tau]; omega⟩
    intro g hg gn
    rw [op.edges] at hg
    simp only [mem_insert,mem_erase] at hg
    rcases hg with eq|rfl|rfl|⟨_,hg⟩
    · exact (gn eq).elim
    · exact up_edge (subset_insert ..) (hT e op.member)
    · exact up_edge (subset_insert ..) (hT e op.member)
    · exact hT _ hg
  · obtain ⟨T,hT,ht⟩ := crit e op.member
    refine ⟨insert y T,?_,lt_of_le_of_lt (card_insert_le ..) (by rw [op.tau]; omega)⟩
    intro g hg gn
    rw [op.edges] at hg
    simp only [mem_insert,mem_erase] at hg
    rcases hg with rfl|eq|rfl|⟨ne,hg⟩
    · exact ⟨y,by simp,mem_insert_self ..⟩
    · exact (gn eq).elim
    · exact ⟨y,mem_insert_self ..,mem_insert_self ..⟩
    · exact to_insert (hT _ hg ne)
  · obtain ⟨T,hT,ht⟩ := crit e op.member
    refine ⟨insert x T,?_,lt_of_le_of_lt (card_insert_le ..) (by rw [op.tau]; omega)⟩
    intro g hg gn
    rw [op.edges] at hg
    simp only [mem_insert,mem_erase] at hg
    rcases hg with rfl|rfl|eq|⟨ne,hg⟩
    · exact ⟨x,mem_insert_self ..,mem_insert_self ..⟩
    · exact ⟨x,mem_insert_self ..,mem_insert_self ..⟩
    · exact (gn eq).elim
    · exact to_insert (hT _ hg ne)
  · obtain ⟨T,hT,ht⟩ := crit a ha
    have ehr := hT e op.member ne.symm
    refine ⟨insert x T,?_,lt_of_le_of_lt (card_insert_le ..) (by rw [op.tau]; omega)⟩
    intro g hg gn
    rw [op.edges] at hg
    simp only [mem_insert,mem_erase] at hg
    rcases hg with rfl|rfl|rfl|⟨_,hg⟩
    · exact ⟨x,mem_insert_self ..,mem_insert_self ..⟩
    · exact ⟨x,mem_insert_self ..,mem_insert_self ..⟩
    · exact to_insert (up_edge (subset_insert ..) ehr)
    · exact to_insert (hT _ hg gn)

private lemma Join.critical {P Q H : Hypergraph V} {e f : Finset V} {x : V}
    (op : Join P Q H e f x) (cp : Critical P) (cq : Critical Q) : Critical H := by
  intro a ha
  have split {g : Finset V} (hg : g ∈ H.edges) : g = e ∪ f ∨ g = insert x e ∨
      g = insert x f ∨ (g ≠ e ∧ g ∈ P.edges) ∨ (g ≠ f ∧ g ∈ Q.edges) := by
    simpa only [op.edges,mem_insert,mem_union,mem_erase] using hg
  rcases split ha with rfl|rfl|rfl|⟨ne,ha⟩|⟨ne,ha⟩
  · obtain ⟨S,hs,sc⟩ := cp e op.left_mem
    obtain ⟨T,ht,tc⟩ := cq f op.right_mem
    refine ⟨insert x (S ∪ T),?_,?_⟩
    · intro g hg gn
      rcases split hg with eq|rfl|rfl|⟨ne,hg⟩|⟨ne,hg⟩
      · exact (gn eq).elim
      · exact ⟨x,mem_insert_self ..,mem_insert_self ..⟩
      · exact ⟨x,mem_insert_self ..,mem_insert_self ..⟩
      · exact to_insert (to_union_left _ (hs _ hg ne))
      · exact to_insert (to_union_right _ (ht _ hg ne))
    · have h1 := card_insert_le x (S ∪ T)
      have h2 := card_union_le S T
      rw [op.tau]; omega
  · obtain ⟨S,hs,sc⟩ := cp e op.left_mem
    obtain ⟨T,_,ht,tc⟩ := Q.optimal
    have hitf := ht f op.right_mem
    refine ⟨S ∪ T,?_,lt_of_le_of_lt (card_union_le ..) (by rw [op.tau]; omega)⟩
    intro g hg gn
    rcases split hg with rfl|eq|rfl|⟨ne,hg⟩|⟨_,hg⟩
    · exact to_union_right _ (up_edge subset_union_right hitf)
    · exact (gn eq).elim
    · exact to_union_right _ (up_edge (subset_insert ..) hitf)
    · exact to_union_left _ (hs _ hg ne)
    · exact to_union_right _ (ht _ hg)
  · obtain ⟨S,_,hs,sc⟩ := P.optimal
    obtain ⟨T,ht,tc⟩ := cq f op.right_mem
    have hite := hs e op.left_mem
    refine ⟨S ∪ T,?_,lt_of_le_of_lt (card_union_le ..) (by rw [op.tau]; omega)⟩
    intro g hg gn
    rcases split hg with rfl|rfl|eq|⟨_,hg⟩|⟨ne,hg⟩
    · exact to_union_left _ (up_edge subset_union_left hite)
    · exact to_union_left _ (up_edge (subset_insert ..) hite)
    · exact (gn eq).elim
    · exact to_union_left _ (hs _ hg)
    · exact to_union_right _ (ht _ hg ne)
  · obtain ⟨S,hs,sc⟩ := cp a ha
    obtain ⟨T,_,ht,tc⟩ := Q.optimal
    have hite := hs e op.left_mem ne.symm
    have hitf := ht f op.right_mem
    refine ⟨S ∪ T,?_,lt_of_le_of_lt (card_union_le ..) (by rw [op.tau]; omega)⟩
    intro g hg gn
    rcases split hg with rfl|rfl|rfl|⟨_,hg⟩|⟨_,hg⟩
    · exact to_union_left _ (up_edge subset_union_left hite)
    · exact to_union_left _ (up_edge (subset_insert ..) hite)
    · exact to_union_right _ (up_edge (subset_insert ..) hitf)
    · exact to_union_left _ (hs _ hg gn)
    · exact to_union_right _ (ht _ hg)
  · obtain ⟨S,_,hs,sc⟩ := P.optimal
    obtain ⟨T,ht,tc⟩ := cq a ha
    have hite := hs e op.left_mem
    have hitf := ht f op.right_mem ne.symm
    refine ⟨S ∪ T,?_,lt_of_le_of_lt (card_union_le ..) (by rw [op.tau]; omega)⟩
    intro g hg gn
    rcases split hg with rfl|rfl|rfl|⟨_,hg⟩|⟨_,hg⟩
    · exact to_union_left _ (up_edge subset_union_left hite)
    · exact to_union_left _ (up_edge (subset_insert ..) hite)
    · exact to_union_right _ (up_edge (subset_insert ..) hitf)
    · exact to_union_left _ (hs _ hg)
    · exact to_union_right _ (ht _ hg gn)

theorem Bad.critical {H : Hypergraph V} (h : Bad H) : Critical H := by
  induction h with
  | atom ha => exact ha.critical
  | fork _ op ih => exact op.critical ih
  | join _ _ op ihp ihq => exact op.critical ihp ihq

/-- Every point on an edge of a critical hypergraph is in a minimum transversal. -/
theorem Critical.optimal_through {H : Hypergraph V} (h : Critical H) {e : Finset V}
    (he : e ∈ H.edges) {x : V} (hx : x ∈ e) :
    ∃ T ⊆ H.vertices, Hits H.edges T ∧ T.card = H.τ ∧ x ∈ T := by
  obtain ⟨S,hs,sc⟩ := h e he
  let T := insert x (S ∩ H.vertices)
  have hit : Hits H.edges T := by
    intro g hg
    by_cases eq : g = e
    · exact ⟨x,eq ▸ hx,mem_insert_self ..⟩
    · obtain ⟨u,ug,us⟩ := hs _ hg eq
      exact ⟨u,ug,mem_insert_of_mem (mem_inter.mpr ⟨us,H.contained g hg ug⟩)⟩
  refine ⟨T,insert_subset (H.contained _ he hx) inter_subset_right,hit,?_,mem_insert_self ..⟩
  have lower := H.tau_le hit
  have upper : T.card ≤ S.card+1 := (card_insert_le ..).trans
    (Nat.add_le_add_right (card_le_card inter_subset_left) 1)
  omega

end SparseTuran.HY
