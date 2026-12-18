import SparseTuran.HY.Middle.PairDegrees

namespace SparseTuran.HY
open Finset Hypergraph Terminal
variable {V : Type*} [DecidableEq V]

def admissibleRoom {H : Hypergraph V} (h : Admissible H) (e : Finset V) (he : e ∈ H.edges) :=
  (h.edge_size e he).1

theorem shrink_pair_edges {H : Hypergraph V} {x : V} {a b : Finset V}
    (room : ∀ e ∈ H.edges, 2 ≤ e.card) (pen : H.pencil x={a,b}) :
    (H.shrink x room).edges = insert (a.erase x) (insert (b.erase x) ((H.edges.erase a).erase b)) := by
  have pa : a ∈ H.pencil x := pen ▸ mem_insert_self ..
  have pb : b ∈ H.pencil x := pen ▸ (by simp : b ∈ ({a,b} : Family V))
  ext f
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    by_cases ea : e=a
    · simp [ea]
    by_cases eb : e=b
    · simp [eb]
    have xe : x ∉ e := by
      intro h
      have member : e ∈ ({a,b} : Family V) := pen ▸ (mem_filter.mpr ⟨he,h⟩ : e ∈ H.pencil x)
      simp [ea,eb] at member
    rw [erase_eq_of_not_mem xe]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨eb,mem_erase.mpr ⟨ea,he⟩⟩))
  · intro h
    rcases mem_insert.mp h with rfl|h
    · exact mem_image_of_mem _ (mem_filter.mp pa).1
    rcases mem_insert.mp h with rfl|h
    · exact mem_image_of_mem _ (mem_filter.mp pb).1
    obtain ⟨fb,hf⟩ := mem_erase.mp h
    obtain ⟨fa,hf⟩ := mem_erase.mp hf
    have miss : x ∉ f := by
      intro h
      have member : f ∈ ({a,b} : Family V) := pen ▸ (mem_filter.mpr ⟨hf,h⟩ : f ∈ H.pencil x)
      simp [fa,fb] at member
    exact mem_image.mpr ⟨f,hf,erase_eq_of_not_mem miss⟩

private theorem sum_insert_le (S : Family V) (e : Finset V) :
    edgeSum (insert e S) ≤ edgeWeight e.card + edgeSum S := by
  by_cases he : e ∈ S
  · simp [insert_eq_of_mem he]
  · simp [edgeSum,sum_insert he]

theorem MinimalFailure.shrink_pair_cost {H : Hypergraph V} (h : MinimalFailure H) {x : V}
    {a b : Finset V} (ab : a≠b) (pen : H.pencil x={a,b}) (sa : 3 ≤ a.card) (sb : 3 ≤ b.card) :
    let J := H.shrink x (admissibleRoom h.admissible)
    6+edgeWeight a.card+edgeWeight b.card <
      edgeWeight (a.erase x).card+edgeWeight (b.erase x).card+(2*b0 J+b1 J) := by
  let J := H.shrink x (admissibleRoom h.admissible)
  change _ < _+(2*b0 J+b1 J)
  have pa : a ∈ H.pencil x := pen ▸ mem_insert_self ..
  have pb : b ∈ H.pencil x := pen ▸ (by simp : b ∈ ({a,b} : Family V))
  obtain ⟨ha,xa⟩ := mem_filter.mp pa
  obtain ⟨hb,xb⟩ := mem_filter.mp pb
  have ea := card_erase_add_one xa
  have eb := card_erase_add_one xb
  have wa := h.admissible.edge_size a ha
  have wb := h.admissible.edge_size b hb
  have edit : J.edges = _ := shrink_pair_edges (admissibleRoom h.admissible) pen
  have ok : Admissible J := by
    constructor
    · intro e he
      rw [edit] at he
      rcases mem_insert.mp he with rfl|he
      · omega
      rcases mem_insert.mp he with rfl|he
      · omega
      exact h.admissible.edge_size _ (mem_of_mem_erase (mem_of_mem_erase he))
    · exact fun z hz => (H.degree_shrink_le x _ z).trans (h.admissible.degree z (mem_erase.mp hz).2)
  have ord : J.vertices.card+1=H.vertices.card := card_erase_add_one (H.contained _ ha xa)
  have sizeE : J.edges.card ≤ H.edges.card := card_image_le
  have sm : size J < size H := by unfold size; omega
  have bad := h.insufficient ok sm (a:=0) (by simpa [J] using H.tau_shrink x (admissibleRoom h.admissible))
  let E := (H.edges.erase a).erase b
  have eq1 : edgeSum (H.edges.erase a)+edgeWeight a.card = edgeSum H.edges := sum_erase_add _ _ ha
  have eq2 : edgeSum E+edgeWeight b.card = edgeSum (H.edges.erase a) :=
    sum_erase_add _ _ (mem_erase.mpr ⟨ab.symm,hb⟩)
  have upper1 := sum_insert_le (insert (b.erase x) E) (a.erase x)
  have upper2 := sum_insert_le E (b.erase x)
  have total : edgeSum J.edges ≤ edgeWeight (a.erase x).card+edgeWeight (b.erase x).card+edgeSum E := by
    rw [edit]
    change edgeSum (insert _ (insert _ E)) ≤ _
    omega
  change 6*H.vertices.card+edgeSum H.edges+2*b0 H+b1 H <
    6*J.vertices.card+edgeSum J.edges+2*b0 J+b1 J+24*0 at bad
  omega

/-- With two original edges removed, a positively weighted exceptional block
must use at least one of the replacement edges. -/
theorem one_replacement_used {H K : Hypergraph V} {a b f g : Finset V}
    (edit : K.edges = insert f (insert g ((H.edges.erase a).erase b))) (four : FourBoundary H)
    {F : Family V} (emb : Embedded K F) (low : (boundary K F).card ≤ 1) : f ∈ F ∨ g ∈ F := by
  by_contra! miss
  have sub : F ⊆ H.edges := by
    intro e he
    have mem := emb.1 he
    rw [edit] at mem
    rcases mem_insert.mp mem with eq|mem
    · exact (miss.1 (eq ▸ he)).elim
    rcases mem_insert.mp mem with eq|mem
    · exact (miss.2 (eq ▸ he)).elim
    exact mem_of_mem_erase (mem_of_mem_erase mem)
  have high := four F ⟨sub,emb.2⟩
  have bound := boundary_two_removed (a:=a) (b:=b) (H:=H) (K:=K)
    (by rw [edit]; exact (subset_insert _ _).trans (subset_insert _ _)) F
  omega

end SparseTuran.HY
