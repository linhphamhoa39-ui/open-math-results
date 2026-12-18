import SparseTuran.Reduction.Packing

namespace SparseTuran.Hypergraph
open Finset
variable {V : Type*} [DecidableEq V]

def rows (H : Hypergraph V) (s : V) : Family V := (H.pencil s).image (·.erase s)

theorem row_uniform {H : Hypergraph V} (four : Uniform H.edges 4) (s : V) :
    Uniform (H.rows s) 3 := by
  intro f hf
  obtain ⟨e,he,rfl⟩ := mem_image.mp hf
  have hs := mem_filter.mp he
  have := card_erase_add_one hs.2
  have := four e hs.1
  omega

theorem erase_pencil_inj (H : Hypergraph V) (s : V) :
    Set.InjOn (fun e : Finset V => e.erase s) (↑(H.pencil s) : Set (Finset V)) := by
  intro e he f hf eq
  change e.erase s = f.erase s at eq
  simpa [insert_erase (mem_filter.mp he).2,insert_erase (mem_filter.mp hf).2] using congrArg (insert s) eq

theorem rows_card (H : Hypergraph V) (s : V) : (H.rows s).card = H.degree s :=
  card_image_of_injOn (H.erase_pencil_inj s)

theorem Packing.row_within {H : Hypergraph V} {C : Finset V} (p : Packing H C)
    {s : V} (hs : s ∈ C) {f : Finset V} (hf : f ∈ H.rows s) : f ⊆ (H.delete C).vertices := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hf
  intro x hx
  obtain ⟨ne,hx⟩ := mem_erase.mp hx
  refine mem_sdiff.mpr ⟨H.contained _ (mem_filter.mp he).1 hx,?_⟩
  intro xc
  exact disjoint_left.mp (p.apart s hs x xc ne.symm) he (mem_filter.mpr ⟨(mem_filter.mp he).1,hx⟩)

theorem Packing.restore_star {H : Hypergraph V} {C : Finset V} (p : Packing H C) {s : V} (hs : s ∈ C) :
    (H.delete (C.erase s)).edges = (H.delete C).edges ∪ H.pencil s := by
  ext e
  constructor
  · intro he
    obtain ⟨he,hd⟩ := mem_filter.mp he
    by_cases mem : s ∈ e
    · exact mem_union_right _ (mem_filter.mpr ⟨he,mem⟩)
    · apply mem_union_left
      refine mem_filter.mpr ⟨he,disjoint_left.mpr ?_⟩
      intro x hx hxc
      by_cases hxs : x = s
      · exact mem (hxs ▸ hx)
      · exact disjoint_left.mp hd hx (mem_erase.mpr ⟨hxs,hxc⟩)
  · intro he
    rcases mem_union.mp he with h|h
    · obtain ⟨h,hd⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨h,hd.mono_right (erase_subset s C)⟩
    · refine mem_filter.mpr ⟨(mem_filter.mp h).1,disjoint_left.mpr ?_⟩
      intro x hx xc
      obtain ⟨nxs,hc⟩ := mem_erase.mp xc
      exact disjoint_left.mp (p.apart s hs x hc nxs.symm) h (mem_filter.mpr ⟨(mem_filter.mp h).1,hx⟩)

theorem Packing.save {H : Hypergraph V} {C : Finset V} (p : Packing H C) {s : V} (hs : s ∈ C)
    {T : Finset V} (residual : Hits (H.delete C).edges T) (star : Hits (H.rows s) T) :
    H.τ + 1 ≤ C.card + T.card := by
  have hit : Hits (H.delete (C.erase s)).edges T := by
    rw [p.restore_star hs]
    intro e he
    rcases mem_union.mp he with hr|hc
    · exact residual e hr
    · obtain ⟨x,hx,xt⟩ := star (e.erase s) (mem_image_of_mem _ hc)
      exact ⟨x,(mem_erase.mp hx).2,xt⟩
  have h := H.tau_delete (C.erase s)
  have h' := (H.delete (C.erase s)).tau_le hit
  have := card_erase_add_one hs
  omega

/-- The exact budget available after removing one packing centre. -/
theorem residual_tau (bh : HY.MixedBound V) {H : Hypergraph V} {m : ℕ} (w : Witness m H)
    {C : Finset V} (hc : Reduction H C) : (H.delete C).τ + C.card = 3*m+1 := by
  let R := H.delete C
  obtain ⟨he,_,sizes⟩ := reduction_tight bh w hc
  have ord : R.vertices.card+C.card = H.vertices.card := card_sdiff_add_card_eq_card hc.within
  have u : Uniform R.edges 4 := H.delete_uniform C w.four
  have b1 := Matching.cm R u
  have b2 := HY.subcubic_four_bound bh u hc.subcubic
  have lift := H.tau_delete C
  change H.τ ≤ C.card + R.τ at lift
  change R.edges.card + _ = _ at he
  change R.τ + _ = _
  have := w.order
  have := w.size
  have := w.hard
  omega

theorem blocked (bh : HY.MixedBound V) {H : Hypergraph V} {m : ℕ} (w : Witness m H)
    {C : Finset V} (max : Maximum H C) {s : V} (hs : s ∈ C) {T : Finset V}
    (hit : Hits (H.delete C).edges T) (sz : T.card ≤ (H.delete C).τ) :
    ¬ Hits (H.rows s) T := by
  intro allrows
  have save := max.1.save hs hit allrows
  have := residual_tau bh w (max.reduction bh w)
  have := w.hard
  omega

end SparseTuran.Hypergraph
