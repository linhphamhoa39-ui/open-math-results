import SparseTuran.HY.Middle.Charge
import SparseTuran.HY.TwoLeaf

namespace SparseTuran.HY
open Finset Hypergraph
variable {V : Type*} [DecidableEq V]

theorem correction_edges_congr {H K : Hypergraph V} (eq : H.edges = K.edges) :
    2*b0 H+b1 H = 2*b0 K+b1 K := by
  cases H
  cases K
  dsimp only at eq
  cases eq
  rfl

theorem MinimalFailure.no_isolate {H : Hypergraph V} (h : MinimalFailure H) {x : V}
    (hx : x ∈ H.vertices) : 0 < H.degree x := by
  by_contra! zero
  have miss (e) (he : e ∈ H.edges) : x ∉ e := by
    intro xe
    have := card_pos.mpr (show (H.pencil x).Nonempty from ⟨e,mem_filter.mpr ⟨he,xe⟩⟩)
    change (H.pencil x).card ≤ 0 at zero
    omega
  let J : Hypergraph V := ⟨H.vertices.erase x,H.edges,fun e he y hy => mem_erase.mpr
    ⟨fun eq => miss e he (eq ▸ hy),H.contained _ he hy⟩,H.nonempty⟩
  have ok : Admissible J := ⟨h.admissible.edge_size,fun v hv => h.admissible.degree v (mem_erase.mp hv).2⟩
  have vc := card_erase_add_one hx
  have order : J.vertices.card+1 = H.vertices.card := vc
  have sm : size J < size H := by unfold size; change J.vertices.card+H.edges.card < _; omega
  have corr : 2*b0 J+b1 J = 2*b0 H+b1 H := correction_edges_congr rfl
  have wt : weight J+6=weight H := by unfold weight; change 6*J.vertices.card + (∑ e ∈ H.edges, _) + 6 = _; omega
  have tau : H.τ=J.τ := tau_edges_congr rfl
  have bad := h.insufficient ok sm (a:=0) (by omega)
  unfold phi at bad
  omega

private theorem leaf_edges {H : Hypergraph V} {e : Finset V} {x : V} (pen : H.pencil x = {e})
    (_xe : x ∈ e) (room : ∀ d ∈ H.edges, 2 ≤ d.card) :
    (H.shrink x room).edges = insert (e.erase x) (H.edges.erase e) := by
  have only (d) (hd : d ∈ H.edges) (xd : x ∈ d) : d=e :=
    mem_singleton.mp (pen ▸ (mem_filter.mpr ⟨hd,xd⟩ : d ∈ H.pencil x))
  have old : e ∈ H.edges := (mem_filter.mp (pen ▸ (mem_singleton_self e) : e ∈ H.pencil x)).1
  ext f
  constructor
  · intro hf
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hf
    by_cases de : d=e
    · exact mem_insert.mpr (.inl (congrArg (fun z : Finset V => z.erase x) de))
    · have hx : x ∉ d := fun h => de (only d hd h)
      rw [erase_eq_of_not_mem hx]
      exact mem_insert_of_mem (mem_erase.mpr ⟨de,hd⟩)
  · intro hf
    rcases mem_insert.mp hf with rfl|hf
    · exact mem_image_of_mem _ old
    · obtain ⟨ne,hd⟩ := mem_erase.mp hf
      have miss : x ∉ f := fun h => ne (only f hd h)
      exact mem_image.mpr ⟨f,hd,erase_eq_of_not_mem miss⟩

private theorem leaf_correction {H : Hypergraph V} {e : Finset V} {x : V}
    (pen : H.pencil x = {e}) (xe : x ∈ e) (room : ∀ d ∈ H.edges, 2 ≤ d.card)
    (fresh : e.erase x ∉ H.edges) (nonempty : (e.erase x).Nonempty) :
    2*b0 (H.shrink x room)+b1 (H.shrink x room) ≤ 2*b0 H+b1 H+2 := by
  let K := H.shrink x room
  have edges : K.edges = insert (e.erase x) (H.edges.erase e) := leaf_edges pen xe room
  have only (d) (hd : d ∈ H.edges) (xd : x ∈ d) : d=e :=
    mem_singleton.mp (pen ▸ (mem_filter.mpr ⟨hd,xd⟩ : d ∈ H.pencil x))
  obtain ⟨y,hy⟩ := nonempty
  apply correction_one_point H K y
  intro F emb avoid
  have new_out : e.erase x ∉ F := fun h => avoid (mem_biUnion.mpr ⟨_,h,hy⟩)
  have sub : F ⊆ H.edges := by
    intro f hf
    have h := emb.1 hf
    rw [edges] at h
    exact mem_of_mem_erase ((mem_insert.mp h).resolve_left (fun eq => new_out (eq ▸ hf)))
  refine ⟨⟨sub,emb.2⟩,?_⟩
  have xs : x ∉ support F := by
    intro h
    obtain ⟨f,hf,xf⟩ := mem_biUnion.mp h
    exact (mem_erase.mp (K.contained f (emb.1 hf) xf)).1 rfl
  let A := boundary H F
  let B := boundary K F
  have kept : A.erase e ⊆ B := by
    intro d hd
    obtain ⟨ne,hd⟩ := mem_erase.mp hd
    obtain ⟨mem,touch⟩ := mem_filter.mp hd
    obtain ⟨inH,out⟩ := mem_sdiff.mp mem
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨?_,out⟩,touch⟩
    rw [edges]; exact mem_insert_of_mem (mem_erase.mpr ⟨ne,inH⟩)
  have bound : A.card ≤ B.card := by
    by_cases whereE : e ∈ A
    · have touch := (mem_filter.mp whereE).2
      obtain ⟨z,ze,zs⟩ := not_disjoint_iff.mp touch
      have diff : z ≠ x := fun eq => xs (eq ▸ zs)
      have shortened : e.erase x ∈ B := mem_filter.mpr ⟨mem_sdiff.mpr
        ⟨by rw [edges]; simp,new_out⟩,not_disjoint_iff.mpr ⟨z,mem_erase.mpr ⟨diff,ze⟩,zs⟩⟩
      have neq : e.erase x ∉ A.erase e :=
        fun h => fresh (mem_sdiff.mp (mem_filter.mp (mem_of_mem_erase h)).1).1
      have num := card_le_card (insert_subset shortened kept)
      rw [card_insert_of_not_mem neq,card_erase_add_one whereE] at num
      exact num
    · rw [erase_eq_of_not_mem whereE] at kept
      exact card_le_card kept
  exact Nat.sub_le_sub_left bound 2

/-- This form precedes linearity or any classification of bad components. -/
theorem MinimalFailure.minimum_degree {H : Hypergraph V} (h : MinimalFailure H) (x : V) (hx : x ∈ H.vertices) :
    2 ≤ H.degree x := by
  by_contra! low
  have pos := h.no_isolate hx
  have deg : H.degree x = 1 := by omega
  obtain ⟨e,pen⟩ := card_eq_one.mp (show (H.pencil x).card = 1 from deg)
  have xe : x ∈ e := (mem_filter.mp (pen ▸ (mem_singleton_self e) : e ∈ H.pencil x)).2
  have he : e ∈ H.edges := (mem_filter.mp (pen ▸ (mem_singleton_self e) : e ∈ H.pencil x)).1
  have hr := h.admissible.edge_size e he
  have sizeE : e.card=3 ∨ e.card=4 := by
    by_contra fail
    have two : e.card=2 := by omega
    have := h.no_two_edge_leaf he two xe
    omega
  let room := fun (d : Finset V) (hd : d ∈ H.edges) => (h.admissible.edge_size d hd).1
  let K := H.shrink x room
  have fresh : e.erase x ∉ H.edges := by
    intro old
    have eq := h.no_contained_edges old he (erase_subset ..)
    have bad : x ∈ e.erase x := by rw [eq]; exact xe
    exact not_mem_erase x e bad
  have newSize := card_erase_add_one xe
  have edit : K.edges = insert (e.erase x) (H.edges.erase e) := leaf_edges pen xe room
  have ok : Admissible K := by
    constructor
    · intro d hd
      rw [edit] at hd
      rcases mem_insert.mp hd with rfl|old
      · omega
      · exact h.admissible.edge_size _ (mem_of_mem_erase old)
    · exact fun v hv => (H.degree_shrink_le x room v).trans (h.admissible.degree v (mem_erase.mp hv).2)
  have vc : K.vertices.card+1=H.vertices.card := card_erase_add_one hx
  have ec : K.edges.card ≤ H.edges.card := card_image_le
  have sm : size K < size H := by unfold size; omega
  have corr := leaf_correction pen xe room fresh (card_pos.mp (by omega))
  change 2*b0 K+b1 K ≤ _ at corr
  have wrong : phi H < phi K+24*0 := h.insufficient ok sm (a:=0) (by simpa [K] using H.tau_shrink x room)
  have edgesum := sum_erase_add H.edges (fun d => edgeWeight d.card) he
  have nef : e.erase x ∉ H.edges.erase e := fun hm => fresh (mem_of_mem_erase hm)
  unfold phi weight at wrong
  rw [edit,sum_insert nef] at wrong
  dsimp only at edgesum
  rcases sizeE with es|es
  · have es' : (e.erase x).card=2 := by omega
    simp [es,es',edgeWeight] at wrong edgesum
    omega
  · have es' : (e.erase x).card=3 := by omega
    simp [es,es',edgeWeight] at wrong edgesum
    omega

end SparseTuran.HY
