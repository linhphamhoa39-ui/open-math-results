import SparseTuran.Hypergraph

namespace SparseTuran.Hypergraph

open Finset
variable {V : Type*} [DecidableEq V]

/-- The hypergraph on the union of the edges of a given family. -/
def onSupport (E : Family V) (hne : ∀ e ∈ E, e.Nonempty) : Hypergraph V where
  vertices := E.biUnion id
  edges := E
  contained := fun e he _ hx => mem_biUnion.mpr ⟨e,he,hx⟩
  nonempty := hne

def trim (H : Hypergraph V) : Hypergraph V := onSupport H.edges H.nonempty

theorem trim_within (H : Hypergraph V) : H.trim.vertices ⊆ H.vertices := by
  intro x hx
  obtain ⟨e, he, hx⟩ := mem_biUnion.mp hx
  exact H.contained e he hx

theorem tau_edges_congr {H G : Hypergraph V} (eq : H.edges = G.edges) : H.τ = G.τ := by
  apply Nat.le_antisymm
  · obtain ⟨T, _, h, ht⟩ := G.optimal
    rw [← ht]
    exact H.tau_le (eq ▸ h)
  · obtain ⟨T, _, h, ht⟩ := H.optimal
    rw [← ht]
    exact G.tau_le (eq ▸ h)

@[simp] theorem trim_tau (H : Hypergraph V) : H.trim.τ = H.τ := tau_edges_congr rfl

theorem mem_trim_iff {H : Hypergraph V} {x : V} : x ∈ H.trim.vertices ↔ 0 < H.degree x := by
  simp [trim,onSupport,degree,pencil,Finset.card_pos,Finset.Nonempty]

/-- Choosing X deletes every edge it meets. Forbidding Y shrinks each surviving
edge, with the side condition used by Henning and Yeo that none disappears. -/
def CanReduce (H : Hypergraph V) (X Y : Finset V) : Prop :=
  ∀ e ∈ H.edges, Disjoint e X → (e \ Y).Nonempty

def reduce (H : Hypergraph V) (X Y : Finset V) (ok : H.CanReduce X Y) : Hypergraph V where
  vertices := (H.vertices \ X) \ Y
  edges := ((H.delete X).edges).image (· \ Y)
  contained := by
    intro f hf x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hf
    obtain ⟨hv, hy⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(H.delete X).contained e he hv,hy⟩
  nonempty := by
    intro f hf
    obtain ⟨e, he, rfl⟩ := mem_image.mp hf
    exact ok e (mem_filter.mp he).1 (mem_filter.mp he).2

theorem lift_reduce (H : Hypergraph V) (X Y : Finset V) (ok : H.CanReduce X Y)
    {T : Finset V} (h : Hits (H.reduce X Y ok).edges T) : Hits H.edges (X ∪ T) := by
  apply H.lift_delete
  intro e he
  obtain ⟨x, hx, ht⟩ := h (e \ Y) (mem_image_of_mem _ he)
  exact ⟨x, (mem_sdiff.mp hx).1, ht⟩

theorem tau_reduce (H : Hypergraph V) (X Y : Finset V) (ok : H.CanReduce X Y) :
    H.τ ≤ X.card + (H.reduce X Y ok).τ := by
  obtain ⟨T, _, h, ht⟩ := (H.reduce X Y ok).optimal
  exact (H.tau_le (H.lift_reduce X Y ok h)).trans ((card_union_le X T).trans (by rw [ht]))

theorem pencil_reduce_subset (H : Hypergraph V) (X Y : Finset V) (ok : H.CanReduce X Y)
    (x : V) : (H.reduce X Y ok).pencil x ⊆ (H.pencil x).image (· \ Y) := by
  intro f hf
  obtain ⟨hf,hxf⟩ := mem_filter.mp hf
  obtain ⟨e, he, rfl⟩ := mem_image.mp hf
  exact mem_image.mpr ⟨e,mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_sdiff.mp hxf).1⟩,rfl⟩

theorem degree_reduce_le (H : Hypergraph V) (X Y : Finset V) (ok : H.CanReduce X Y) (x : V) :
    (H.reduce X Y ok).degree x ≤ H.degree x :=
  (card_le_card (H.pencil_reduce_subset X Y ok x)).trans card_image_le

theorem size_reduce_le (H : Hypergraph V) (X Y : Finset V) (ok : H.CanReduce X Y) :
    (H.reduce X Y ok).edges.card ≤ H.edges.card :=
  card_image_le.trans (card_le_card (filter_subset _ _))

/-- The erased edge determines its unique parent when all parent edges have
the same cardinality. -/
theorem erase_injOn {E : Family V} {r : ℕ} (h : Uniform E r) (x : V) :
    Set.InjOn (fun e : Finset V => e.erase x) (↑E : Set (Finset V)) := by
  intro e he f hf eq
  change e.erase x = f.erase x at eq
  by_cases hxe : x ∈ e <;> by_cases hxf : x ∈ f
  · simpa [insert_erase hxe, insert_erase hxf] using congrArg (insert x) eq
  · have hc := congrArg Finset.card eq
    rw [erase_eq_of_not_mem hxf] at hc
    have := card_erase_add_one hxe
    have := h e he
    have := h f hf
    omega
  · have hc := congrArg Finset.card eq
    rw [erase_eq_of_not_mem hxe] at hc
    have := card_erase_add_one hxf
    have := h e he
    have := h f hf
    omega
  · simpa [erase_eq_of_not_mem hxe,erase_eq_of_not_mem hxf] using eq

def shrink (H : Hypergraph V) (x : V) (hasRoom : ∀ e ∈ H.edges, 2 ≤ e.card) : Hypergraph V where
  vertices := H.vertices.erase x
  edges := H.edges.image (·.erase x)
  contained := by
    intro f hf y hy
    obtain ⟨e, he, rfl⟩ := mem_image.mp hf
    exact mem_erase.mpr ⟨(mem_erase.mp hy).1,H.contained e he (mem_erase.mp hy).2⟩
  nonempty := by
    intro f hf
    obtain ⟨e,he,rfl⟩ := mem_image.mp hf
    apply card_pos.mp
    have h := hasRoom e he
    rw [card_erase_eq_ite]
    split_ifs <;> omega

theorem tau_shrink (H : Hypergraph V) (x : V) (hr : ∀ e ∈ H.edges, 2 ≤ e.card) :
    H.τ ≤ (H.shrink x hr).τ := by
  obtain ⟨T,_,h,ht⟩ := (H.shrink x hr).optimal
  rw [← ht]
  apply H.tau_le
  intro e he
  obtain ⟨y,hy,ht⟩ := h (e.erase x) (mem_image_of_mem _ he)
  exact ⟨y,(mem_erase.mp hy).2,ht⟩

theorem degree_shrink_le (H : Hypergraph V) (x : V) (hr : ∀ e ∈ H.edges, 2 ≤ e.card) (z : V) :
    (H.shrink x hr).degree z ≤ H.degree z := by
  apply le_trans _ (card_image_le (s:=H.pencil z) (f:=fun e => e.erase x))
  apply card_le_card
  intro f hf
  obtain ⟨hf,hz⟩ := mem_filter.mp hf
  obtain ⟨e,he,rfl⟩ := mem_image.mp hf
  exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,(mem_erase.mp hz).2⟩,rfl⟩

end SparseTuran.Hypergraph
