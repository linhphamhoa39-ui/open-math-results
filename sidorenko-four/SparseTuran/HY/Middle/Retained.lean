import SparseTuran.HY.Middle.ShrinkPair
import SparseTuran.HY.Middle.TwoDegree

namespace SparseTuran.HY
open Finset Hypergraph
variable {V : Type*} [DecidableEq V]

/-- If two edges have equal erasures, one is contained in the other. -/
theorem erase_comparable {e f : Finset V} {x : V} (eq : e.erase x=f.erase x) : e⊆f ∨ f⊆e := by
  by_cases xf : x ∈ f
  · left
    intro z ze
    by_cases zx : z=x
    · exact zx ▸ xf
    · exact mem_of_mem_erase (eq ▸ (mem_erase.mpr ⟨zx,ze⟩ : z ∈ e.erase x))
  · right
    intro z zf
    have zx : z≠x := fun h => xf (h ▸ zf)
    exact mem_of_mem_erase (eq ▸ (mem_erase.mpr ⟨zx,zf⟩ : z ∈ f.erase x))

theorem MinimalFailure.erase_injective {H : Hypergraph V} (h : MinimalFailure H) (x : V) :
    Set.InjOn (fun e : Finset V => e.erase x) (↑H.edges : Set (Finset V)) := by
  intro e he f hf eq
  rcases erase_comparable eq with ef|fe
  · exact h.no_contained_edges he hf ef
  · exact (h.no_contained_edges hf he fe).symm

theorem pencil_of_shrink (H : Hypergraph V) (x : V) (room : ∀ e ∈ H.edges, 2 ≤ e.card)
    {v : V} (ne : v≠x) :
    (H.shrink x room).pencil v = (H.pencil v).image (·.erase x) := by
  ext e
  constructor
  · intro h
    obtain ⟨he,ve⟩ := mem_filter.mp h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hf,(mem_erase.mp ve).2⟩)
  · intro h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    obtain ⟨hf,vf⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_image_of_mem _ hf,mem_erase.mpr ⟨ne,vf⟩⟩

theorem MinimalFailure.shrink_min_degree {H : Hypergraph V} (h : MinimalFailure H) (x : V) {v : V}
    (hv : v ∈ (H.shrink x (admissibleRoom h.admissible)).vertices) :
    2 ≤ (H.shrink x (admissibleRoom h.admissible)).degree v := by
  obtain ⟨ne,hv⟩ := mem_erase.mp hv
  have eq : (H.shrink x (admissibleRoom h.admissible)).degree v=H.degree v := by
    rw [degree,pencil_of_shrink H x _ ne]
    exact card_image_of_injOn ((h.erase_injective x).mono (show (↑(H.pencil v) : Set (Finset V)) ⊆ ↑H.edges
      from fun _ hi => (mem_filter.mp hi).1))
  rw [eq]
  exact h.minimum_degree v hv

theorem PairOrigin.named {E : Family V} {x y : V} (_xy : x ≠ y) (origin : PairOrigin E {x,y}) :
    ∃ t : Finset V, t.card=2 ∧ x ∉ t ∧ y ∉ t ∧ insert x t ∈ E ∧ insert y t ∈ E := by
  obtain ⟨u,v,t,eq,uv,sz,ut,vt,uu,vv⟩ := origin
  have eu : u=x ∨ u=y := by
    have hu : u ∈ ({x,y} : Finset V) := eq ▸ mem_insert_self ..
    simpa using hu
  have ev : v=x ∨ v=y := by
    have hv : v ∈ ({x,y} : Finset V) := eq ▸ (by simp : v ∈ ({u,v} : Finset V))
    simpa using hv
  rcases eu with ux|uy
  · have vy : v=y := ev.resolve_left (fun vx => uv (ux.trans vx.symm))
    exact ⟨t,sz,ux ▸ ut,vy ▸ vt,ux ▸ uu,vy ▸ vv⟩
  · have vx : v=x := ev.resolve_right (fun vy => uv (uy.trans vy.symm))
    exact ⟨t,sz,vx ▸ vt,uy ▸ ut,vx ▸ vv,uy ▸ uu⟩

end SparseTuran.HY
