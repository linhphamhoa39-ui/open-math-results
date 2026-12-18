import SparseTuran.LargeStructure.Deletion

namespace SparseTuran.LargeStructure

open Finset Matching

variable {V : Type*} [DecidableEq V]

def rows (R : Hypergraph V) (p : V) : Family V := (R.pencil p).image (fun e => e.erase p)

theorem rows_size (R : Hypergraph V) (p : V) : (rows R p).card = R.degree p := by
  apply card_image_of_injOn
  intro e he f hf eq
  have e' := insert_erase (mem_filter.mp he).2
  have f' := insert_erase (mem_filter.mp hf).2
  exact e'.symm.trans ((congrArg (insert p) eq).trans f')

theorem row_properties (R : Hypergraph V) (p : V) (u : Uniform R.edges 4) (t : Finset V)
    (ht : t ∈ rows R p) : t.card = 3 ∧ t ⊆ (R.delete {p}).vertices ∧ p ∉ t := by
  obtain ⟨e,h,rfl⟩ := mem_image.mp ht
  obtain ⟨he,hp⟩ := mem_filter.mp h
  refine ⟨by rw [card_erase_of_mem hp,u e he],?_,not_mem_erase _ _⟩
  intro v hv
  exact mem_sdiff.mpr ⟨R.contained e he (mem_erase.mp hv).2,
    fun h => (mem_erase.mp hv).1 (mem_singleton.mp h)⟩

theorem restore_edges (R : Hypergraph V) (p : V) :
    R.edges = (R.delete {p}).edges ∪ (rows R p).image (insert p) := by
  ext e
  constructor
  · intro he
    by_cases hp : p ∈ e
    · exact mem_union_right _ (mem_image.mpr ⟨e.erase p,
        mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hp⟩,rfl⟩,insert_erase hp⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨he,disjoint_singleton_right.mpr hp⟩)
  · intro h
    rcases mem_union.mp h with h|h
    · exact (mem_filter.mp h).1
    · obtain ⟨r,hr,rfl⟩ := mem_image.mp h
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hr
      rw [insert_erase (mem_filter.mp hf).2]
      exact (mem_filter.mp hf).1

theorem rows_cover_pair (R : Hypergraph V) (p : V) {m : ℕ}
    (d : AfterDeletion (R.delete {p}) m) (mindeg : ∀ v ∈ R.vertices, 2 ≤ R.degree v) :
    d.X ∪ d.Y ⊆ (rows R p).biUnion id := by
  intro v hv
  have vG : v ∈ (R.delete {p}).vertices := d.vertices.symm ▸ mem_union_left _ hv
  have vH := (mem_sdiff.mp vG).1
  have vp : v ≠ p := fun eq => (mem_sdiff.mp vG).2 (mem_singleton.mpr eq)
  by_contra no
  have only (e : Finset V) (he : e ∈ R.pencil v) : e = d.X ∨ e = d.Y := by
    obtain ⟨her,hve⟩ := mem_filter.mp he
    have pe : p ∉ e := by
      intro hp
      apply no
      exact mem_biUnion.mpr ⟨e.erase p,mem_image.mpr ⟨e,mem_filter.mpr ⟨her,hp⟩,rfl⟩,
        mem_erase.mpr ⟨vp,hve⟩⟩
    have g : e ∈ (R.delete {p}).edges := mem_filter.mpr ⟨her,disjoint_singleton_right.mpr pe⟩
    rw [d.edges] at g
    rcases mem_union.mp g with h|h
    · simpa using h
    · obtain ⟨T,hT,het⟩ := mem_biUnion.mp h
      have vg : v ∈ d.triangles.biUnion ground :=
        mem_biUnion.mpr ⟨T,hT,mem_biUnion.mpr ⟨e,het,hve⟩⟩
      exact (disjoint_left.mp d.apart hv vg).elim
  have low : (R.pencil v).card ≤ 1 := by
    rcases mem_union.mp hv with hx|hy
    · have sub : R.pencil v ⊆ {d.X} := by
        intro e he
        rcases only e he with rfl|rfl
        · exact mem_singleton_self _
        · exact (disjoint_left.mp d.disjoint hx (mem_filter.mp he).2).elim
      simpa using card_le_card sub
    · have sub : R.pencil v ⊆ {d.Y} := by
        intro e he
        rcases only e he with rfl|rfl
        · exact (disjoint_left.mp d.disjoint (mem_filter.mp he).2 hy).elim
        · exact mem_singleton_self _
      simpa using card_le_card sub
  have deg := mindeg v vH
  change 2 ≤ (R.pencil v).card at deg
  omega

/-- The three restored triples cannot all be met by one vertex from each
isolated four-edge and an optional prescribed point on the remaining triangles. -/
theorem row_obstruction (R : Hypergraph V) (p : V) {m : ℕ}
    (d : AfterDeletion (R.delete {p}) m) (hard : 2*m+1 ≤ R.τ)
    (x y z : V) (hx : x ∈ d.X) (hy : y ∈ d.Y) :
    ¬ (∀ e ∈ rows R p, x ∈ e ∨ y ∈ e ∨ (z ∈ e ∧ z ∈ d.triangles.biUnion ground)) := by
  intro good
  obtain ⟨T,ht,ct,zt⟩ := choices z d.triangles d.models
  let U := insert x (insert y T)
  have hit : Hits R.edges U := by
    intro e he
    rw [restore_edges,d.edges] at he
    rcases mem_union.mp he with he|he
    · rcases mem_union.mp he with h|h
      · rcases mem_insert.mp h with rfl|h
        · exact ⟨x,hx,by simp [U]⟩
        · obtain rfl := mem_singleton.mp h
          exact ⟨y,hy,by simp [U]⟩
      · obtain ⟨v,hv,tt⟩ := ht e h
        exact ⟨v,hv,by simp [U,tt]⟩
    · obtain ⟨t,ht',rfl⟩ := mem_image.mp he
      rcases good t ht' with h|h|⟨h,vg⟩
      · exact ⟨x,mem_insert_of_mem h,by simp [U]⟩
      · exact ⟨y,mem_insert_of_mem h,by simp [U]⟩
      · exact ⟨z,mem_insert_of_mem h,by simp [U,zt vg]⟩
  have lower := R.tau_le hit
  have upper := card_insert_le x (insert y T)
  have step := card_insert_le y T
  have num := d.number
  change R.τ ≤ (insert x (insert y T)).card at lower
  omega

end SparseTuran.LargeStructure
