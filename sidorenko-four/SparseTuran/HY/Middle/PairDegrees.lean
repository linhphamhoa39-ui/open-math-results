import SparseTuran.HY.Middle.Cut

namespace SparseTuran.HY
open Finset Hypergraph Terminal
variable {V : Type*} [DecidableEq V]

/-- Both points shared by a triple and a quadruple must have degree two.
A single further edge can be paid for by selecting one common point and
deleting both. -/
theorem mixed_outside_empty {H : Hypergraph V} (h : MinimalFailure H) (fb : FourBoundary H)
    {a b : Finset V} (ha : a ∈ H.edges) (hb : b ∈ H.edges) (sa : a.card=3) (sb : b.card=4)
    (sc : (a∩b).card=2) : outsidePair H a b = ∅ := by
  let S := a∩b
  have size : S.card=2 := sc
  have suba : S ⊆ a := inter_subset_left
  have subb : S ⊆ b := inter_subset_right
  have ab : a ≠ b := fun eq => by rw [eq,sb] at sa; omega
  have nonempty := card_pos.mp (show 0<S.card by omega)
  by_contra ne
  have low := mixed_outside_le_one h fb ha hb sa sb sc
  have pos := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ne)
  obtain ⟨g,only⟩ := card_eq_one.mp (show (outsidePair H a b).card=1 by omega)
  have gg : g ∈ outsidePair H a b := only ▸ mem_singleton_self g
  obtain ⟨left,touch⟩ := mem_filter.mp gg
  obtain ⟨gb,left⟩ := mem_erase.mp left
  obtain ⟨ga,hg⟩ := mem_erase.mp left
  obtain ⟨z,zg,zs⟩ := not_disjoint_iff.mp touch
  have removed : lost H S = {a,b,g} := by
    ext e
    constructor
    · intro he
      obtain ⟨he,absent⟩ := mem_sdiff.mp he
      by_cases ea : e=a
      · exact mem_insert.mpr (.inl ea)
      by_cases eb : e=b
      · exact mem_insert_of_mem (mem_insert.mpr (.inl eb))
      have touch : ¬ Disjoint e S := fun d => absent (mem_filter.mpr ⟨he,d⟩)
      have ex : e ∈ outsidePair H a b := mem_filter.mpr ⟨mem_erase.mpr ⟨eb,mem_erase.mpr ⟨ea,he⟩⟩,touch⟩
      exact mem_insert_of_mem (mem_insert_of_mem (only ▸ ex))
    · intro he
      have pick (f : Finset V) (hf : f ∈ H.edges) (zf : z ∈ f) : f ∈ lost H S :=
        mem_sdiff.mpr ⟨hf,fun kept => disjoint_left.mp (mem_filter.mp kept).2 zf zs⟩
      rcases mem_insert.mp he with rfl|he
      · exact pick _ ha (suba zs)
      rcases mem_insert.mp he with rfl|he
      · exact pick _ hb (subb zs)
      · exact mem_singleton.mp he ▸ pick _ hg zg
  have take : Hits (lost H S) {z} := by
    rw [removed]
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact ⟨z,suba zs,by simp⟩
    rcases mem_insert.mp he with rfl|he
    · exact ⟨z,subb zs,by simp⟩
    · exact ⟨z,mem_singleton.mp he ▸ zg,by simp⟩
  have sum : (a \ S).card+S.card=a.card := card_sdiff_add_card_eq_card suba
  obtain ⟨v,thin⟩ := card_eq_one.mp (show (a \ S).card=1 by omega)
  have corr := correction_thin_cut fb (S:=S) (a:=a) (b:=b) (g:=g) (v:=v) (by rw [removed]) (by rw [thin])
  rw [h.b0_zero,h.b1_zero] at corr
  have lower := h.cut_cost S (suba.trans (H.contained _ ha)) nonempty take
  have floor : 4 ≤ edgeWeight g.card := by simp [edgeWeight]; split_ifs <;> omega
  simp [removed,edgeSum,ab,ga.symm,gb.symm,sa,sb,size,edgeWeight] at lower
  unfold edgeWeight at floor
  omega

theorem mixed_pencil {H : Hypergraph V} (h : MinimalFailure H) (fb : FourBoundary H)
    {a b : Finset V} (ha : a ∈ H.edges) (hb : b ∈ H.edges) (sa : a.card=3) (sb : b.card=4)
    (sc : (a∩b).card=2) {x : V} (hx : x ∈ a∩b) : H.pencil x={a,b} := by
  have none := mixed_outside_empty h fb ha hb sa sb sc
  ext e
  constructor
  · intro mem
    by_contra absent
    have ea : e≠a := fun eq => absent (mem_insert.mpr (.inl eq))
    have eb : e≠b := fun eq => absent (mem_insert_of_mem (mem_singleton.mpr eq))
    obtain ⟨he,xe⟩ := mem_filter.mp mem
    have present : e ∈ outsidePair H a b := mem_filter.mpr
      ⟨mem_erase.mpr ⟨eb,mem_erase.mpr ⟨ea,he⟩⟩,not_disjoint_iff.mpr ⟨x,xe,hx⟩⟩
    simp [none] at present
  · intro mem
    rcases mem_insert.mp mem with rfl|eq
    · exact mem_filter.mpr ⟨ha,(mem_inter.mp hx).1⟩
    · exact mem_singleton.mp eq ▸ mem_filter.mpr ⟨hb,(mem_inter.mp hx).2⟩

end SparseTuran.HY
