import SparseTuran.HY.Middle.Leaf
import SparseTuran.HY.Terminal.Charges

namespace SparseTuran.HY
open Finset Terminal Hypergraph
variable {V : Type*} [DecidableEq V]

theorem partner {E : Family V} (two : E.card=2) {e : Finset V} (he : e ∈ E) :
    ∃ f, f ≠ e ∧ E={e,f} := by
  obtain ⟨f,eq⟩ := card_eq_one.mp (show (E.erase e).card=1 by rw [card_erase_of_mem he,two])
  have hf : f ∈ E.erase e := eq ▸ mem_singleton_self f
  exact ⟨f,(mem_erase.mp hf).1,by rw [← eq,insert_erase he]⟩

theorem partner_at {H : Hypergraph V} {v : V} (two : 2 ≤ H.degree v) {e : Finset V}
    (he : e ∈ H.edges) (ve : v ∈ e) : ∃ f ∈ H.edges, f ≠ e ∧ v ∈ f := by
  have pe : e ∈ H.pencil v := mem_filter.mpr ⟨he,ve⟩
  have count := card_erase_add_one pe
  change 2 ≤ (H.pencil v).card at two
  obtain ⟨f,hf⟩ := card_pos.mp (show 0 < ((H.pencil v).erase e).card by omega)
  obtain ⟨ne,hf⟩ := mem_erase.mp hf
  exact ⟨f,(mem_filter.mp hf).1,ne,(mem_filter.mp hf).2⟩

theorem correction_linear_mindeg {J : Hypergraph V} (lin : Linear J)
    (mindeg : ∀ v ∈ J.vertices, 2 ≤ J.degree v) : 2*b0 J+b1 J=0 := by
  apply no_correction lin
  intro d hd wd
  obtain ⟨v,z,ne,ed⟩ := card_eq_two.mp wd
  have vd : v ∈ d := ed ▸ mem_insert_self ..
  have zd : z ∈ d := ed ▸ (by simp : z ∈ ({v,z} : Finset V))
  obtain ⟨f,hf,fd,vf⟩ := partner_at (mindeg _ (J.contained _ hd vd)) hd vd
  obtain ⟨g,hg,gd,zg⟩ := partner_at (mindeg _ (J.contained _ hd zd)) hd zd
  have fg : f ≠ g := by
    intro eq
    exact fd (unique_edge lin hf hd ne vf vd (eq ▸ zg) zd)
  have ext (e : Finset V) (he : e ∈ J.edges) (ne : e ≠ d) {y : V} (ye : y ∈ e) (yd : y ∈ d) :
      e ∈ boundary J {d} :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,by simpa using ne⟩,not_disjoint_iff.mpr
      ⟨y,ye,by simpa [support] using yd⟩⟩
  have bound := card_le_card (insert_subset (ext _ hf fd vf vd) (singleton_subset_iff.mpr (ext _ hg gd zg zd)))
  simpa [fg] using bound

theorem single_degree {H : Hypergraph V} (lin : Linear H) (x : V) (room : Room H ∅ {x})
    {z : V} (zx : z ≠ x) : (reduced H ∅ {x} room).degree z = H.degree z := by
  let K := reduced H ∅ {x} room
  have ed : K.edges = H.edges.image (· \ {x}) := by simp [K,reduced,Hypergraph.reduce]
  have eq : K.pencil z = (H.pencil z).image (· \ {x}) := by
    ext f
    constructor
    · intro h
      obtain ⟨he,zf⟩ := mem_filter.mp h
      rw [ed] at he
      obtain ⟨e,src,rfl⟩ := mem_image.mp he
      exact mem_image_of_mem _ (mem_filter.mpr ⟨src,(mem_sdiff.mp zf).1⟩)
    · intro h
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨ed ▸ mem_image_of_mem _ (mem_filter.mp he).1,
        mem_sdiff.mpr ⟨(mem_filter.mp he).2,by simpa using zx⟩⟩
  have inj := erase_injective lin ∅ {x} room
  rw [delete_empty] at inj
  change (K.pencil z).card = _
  rw [eq]
  exact card_image_of_injOn (inj.mono (show (↑(H.pencil z) : Set (Finset V)) ⊆ ↑H.edges from
    fun _ he => (mem_filter.mp he).1))

/-- Claim 15. At a two-valent point both incident edges are triples. -/
theorem MinimalFailure.degree_two_triples {H : Hypergraph V} (h : MinimalFailure H) (lin : Linear H)
    (sz : LegalSizes H) (x : V) (hx : x ∈ H.vertices) (deg : H.degree x=2) (e : Finset V)
    (he : e ∈ H.pencil x) : e.card=3 := by
  by_contra ne
  have size := sz e (mem_filter.mp he).1
  have four : e.card=4 := by omega
  obtain ⟨f,fe,pen⟩ := partner deg he
  have S : SingleLoss H ∅ {x} := by
    intro d _
    exact (card_le_card (inter_subset_right (s₁:=d) (s₂:={x}))).trans (by simp)
  let r := single_room sz S
  let J := reduced H ∅ {x} r
  have corr : 2*b0 J+b1 J=0 := by
    apply correction_linear_mindeg (linear_reduce lin _ _ r.can)
    intro z hz
    have zr := mem_sdiff.mp hz
    have zx : z ≠ x := fun eq => zr.2 (mem_singleton.mpr eq)
    change 2 ≤ (reduced H ∅ {x} r).degree z
    rw [single_degree lin x r zx]
    exact h.minimum_degree z (mem_sdiff.mp zr.1).1
  apply forbidden h lin ∅ {x} (by simpa using hx) (by simp) r (allowance:=0) corr.le
  have bill := total_damage sz S
  have width := sz f (mem_filter.mp (pen ▸ (by simp : f ∈ ({e,f} : Family V)) : f ∈ H.pencil x)).1
  have cost : atCost H ∅ x ≤ 6 := by
    unfold atCost
    rw [delete_empty,pen]
    rcases width with ft|ft <;> simp [Terminal.penalty,fe.symm,four,ft]
  simp at bill
  simp [lost,edgeSum]
  omega

end SparseTuran.HY
