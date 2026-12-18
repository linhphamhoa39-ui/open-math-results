import SparseTuran.HY.Terminal.Charges

namespace SparseTuran.HY.Terminal

open Finset

variable {V : Type*} [DecidableEq V] {H : Hypergraph V}

/-- Pencils at two retained points of a shortened edge overlap only in their parent. -/
def outsidePair (H : Hypergraph V) (e : Finset V) (x y : V) :=
  (H.pencil x).erase e ∪ (H.pencil y).erase e

theorem outsidePair_card (lin : Linear H) {e : Finset V} (he : e ∈ H.edges) {x y : V}
    (xy : x ≠ y) (xe : x ∈ e) (ye : y ∈ e) :
    (outsidePair H e x y).card + 2 = H.degree x + H.degree y := by
  have a := card_erase_add_one (mem_filter.mpr ⟨he,xe⟩ : e ∈ H.pencil x)
  change ((H.pencil x).erase e).card + 1 = (H.pencil x).card at a
  have b := card_erase_add_one (mem_filter.mpr ⟨he,ye⟩ : e ∈ H.pencil y)
  change ((H.pencil y).erase e).card + 1 = (H.pencil y).card at b
  have dis : Disjoint ((H.pencil x).erase e) ((H.pencil y).erase e) := by
    rw [disjoint_left]
    intro f hf hg
    obtain ⟨ne,hf⟩ := mem_erase.mp hf
    exact ne (unique_edge lin (mem_filter.mp hf).1 he xy (mem_filter.mp hf).2 xe
      (mem_filter.mp (mem_erase.mp hg).2).2 ye)
  rw [outsidePair,card_union_of_disjoint dis]
  change _ = (H.pencil x).card + (H.pencil y).card
  omega

theorem mem_outsidePair {e f : Finset V} {x y : V} :
    f ∈ outsidePair H e x y ↔ f ∈ H.edges ∧ f ≠ e ∧ (x ∈ f ∨ y ∈ f) := by
  simp [outsidePair,Hypergraph.pencil]
  tauto

/-- Any outside edge that survives deletion gives a distinct boundary edge at
the reduced pair. A marked removed edge missing the pair saves one slot. -/
theorem pair_boundary {u x y : V} {Y base parent : Finset V} (lin : Linear H)
    (r : Room H {u} Y) (keep : parent ∈ (H.delete {u}).edges)
    (xe : x ∈ parent \ Y) (ye : y ∈ parent \ Y)
    (miss : base ∉ outsidePair H parent x y) {L : Family V} (marked : base ∈ L)
    (loss : ∀ f ∈ outsidePair H parent x y, u ∈ f → f ∈ L) :
    (outsidePair H parent x y).card + 1 ≤ L.card +
      (boundary (reduced H {u} Y r) {parent \ Y}).card := by
  classical
  let S := outsidePair H parent x y
  let alive := S.filter (u ∉ ·)
  let dead := S.filter (u ∈ ·)
  have cut : dead.card + alive.card = S.card := by
    exact filter_card_add_filter_neg_card_eq_card (u ∈ ·)
  have ds : dead ⊆ L.erase base := by
    intro f hf
    obtain ⟨hS,hu⟩ := mem_filter.mp hf
    exact mem_erase.mpr ⟨fun eq => miss (eq ▸ hS),loss f hS hu⟩
  have living (f : Finset V) (hf : f ∈ alive) : f ∈ (H.delete {u}).edges := by
    obtain ⟨hS,no⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨(mem_outsidePair.mp hS).1,by simpa using no⟩
  have sub : alive.image (· \ Y) ⊆ boundary (reduced H {u} Y r) {parent \ Y} := by
    intro d hd
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hd
    have hS := mem_outsidePair.mp (mem_filter.mp hf).1
    have stay := living f hf
    have ne := fun eq => hS.2.1 (erase_injective lin {u} Y r stay keep eq)
    apply mem_filter.mpr
    refine ⟨mem_sdiff.mpr ⟨mem_image.mpr ⟨f,stay,rfl⟩,fun eq => ne (mem_singleton.mp eq)⟩,?_⟩
    rw [show support ({parent \ Y} : Family V) = parent \ Y by simp [support]]
    apply not_disjoint_iff.mpr
    rcases hS.2.2 with hx|hy
    · exact ⟨x,mem_sdiff.mpr ⟨hx,(mem_sdiff.mp xe).2⟩,xe⟩
    · exact ⟨y,mem_sdiff.mpr ⟨hy,(mem_sdiff.mp ye).2⟩,ye⟩
  have inj : Set.InjOn (fun f => f \ Y) alive := fun a ha b hb =>
    erase_injective lin {u} Y r (living a ha) (living b hb)
  have ac := card_le_card sub
  rw [card_image_of_injOn inj] at ac
  have dc := card_le_card ds
  have lc := card_erase_add_one marked
  change S.card + 1 ≤ _
  omega

/-- A shortened triple disjoint from the chosen point meets the marked triple
only at its erased point. -/
theorem base_misses_pair (lin : Linear H) {u x y : V} {Y base parent : Finset V}
    (bas : base ∈ H.edges) (keep : parent ∈ (H.delete {u}).edges)
    {z : V} (zb : z ∈ base) (zp : z ∈ parent) (zy : z ∈ Y)
    (xe : x ∈ parent \ Y) (ye : y ∈ parent \ Y) :
    base ∉ outsidePair H parent x y := by
  intro hm
  obtain ⟨_,ne,m⟩ := mem_outsidePair.mp hm
  have both (v : V) (hv : v ∈ parent \ Y) (vb : v ∈ base) : False := by
    exact ne (unique_edge lin bas (mem_filter.mp keep).1
      (show v ≠ z from fun h => (mem_sdiff.mp hv).2 (h.symm ▸ zy)) vb (mem_sdiff.mp hv).1 zb zp)
  exact m.elim (both x xe) (both y ye)

end SparseTuran.HY.Terminal
