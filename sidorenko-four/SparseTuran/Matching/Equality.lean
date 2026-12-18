import SparseTuran.Matching.Models
import SparseTuran.Matching.Closure

namespace SparseTuran.Matching

open Finset

variable {V : Type*} [DecidableEq V]

/-- Every nonempty equality graph contains an isolated H4 or H6 on the original
carrier. This is the form used for peeling components. -/
theorem cm_equal_component (H : Hypergraph V) (size : Uniform H.edges 4)
    (equal : 6*H.τ = H.vertices.card + 2*H.edges.card) (nonempty : H.edges.Nonempty) :
    ∃ D, IsolatedModel H D := by
  classical
  let L := doublePoints H.vertices H.edges
  let ends := incident H.edges
  obtain ⟨M,maximum⟩ := exists_maximum L ends
  have tight := cm_equal_links H size equal maximum
  have two (v : V) (hv : v ∈ L) : (ends v).card = 2 := (mem_filter.mp hv).2
  have degree (e : Finset V) : (linksAt L ends e).card ≤ 4 := dual_degree _ _ size e
  by_cases empty : M = ∅
  · have zero : L.card = 0 := by simpa [empty] using tight
    obtain ⟨e,he⟩ := nonempty
    refine ⟨{e},.singleton e (size e he),singleton_subset_iff.mpr he,?_⟩
    intro f hf away
    simp only [singleton_biUnion,id_eq]
    rw [disjoint_left]
    intro v hvf hve
    have ef : e ≠ f := fun eq => away (mem_singleton.mpr eq.symm)
    have points : {e,f} ⊆ ends v := insert_subset_iff.mpr
      ⟨mem_filter.mpr ⟨he,hve⟩,singleton_subset_iff.mpr (mem_filter.mpr ⟨hf,hvf⟩)⟩
    have atLeast := card_le_card points
    have inV := H.contained e he hve
    have atMost := cm_equal_degree H size equal v inV
    change (ends v).card ≤ 2 at atMost
    have both : (ends v).card = 2 := le_antisymm atMost (by simpa [ef] using atLeast)
    have vl : v ∈ L := mem_filter.mpr ⟨inV,both⟩
    exact not_mem_empty v (card_eq_zero.mp zero ▸ vl)
  have all : ∀ k ∈ M, ∃ w, Pocket L M ends k w :=
    fun k hk => exists_pocket maximum two degree tight hk
  obtain ⟨m,hm⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨w,p⟩ := all m hm
  let D := insert w (ends m)
  have mL := maximum.sub hm
  have wout : w ∉ ends m := fun h => p.fresh (ends_covered hm h)
  have dsize : D.card = 3 := by simp [D,wout,two m mL]
  obtain ⟨ext4,matched4⟩ := tight_at_pair maximum two degree tight hm
  have w4 : (linksAt L ends w).card = 4 := p.external_eq ▸ ext4
  have d4 (e : Finset V) (he : e ∈ D) : (linksAt L ends e).card = 4 := by
    rcases mem_insert.mp he with rfl|hm'
    · exact w4
    · exact matched4 e hm'
  have sub : D ⊆ H.edges := by
    intro e he
    have eq := d4 e he
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (linksAt L ends e).card by omega)
    exact (mem_filter.mp (mem_filter.mp hv).2).1
  have fromL (e : Finset V) (he : e ∈ D) (v : V) (hv : v ∈ e) : v ∈ L := by
    have ins : linksAt L ends e ⊆ e := fun _ h => (mem_filter.mp (mem_filter.mp h).2).2
    have eq := eq_of_subset_of_card_le ins (by rw [d4 e he,size e (sub he)])
    exact (mem_filter.mp (eq.symm ▸ hv : v ∈ linksAt L ends e)).1
  have closed (e : Finset V) (he : e ∈ D) (v : V) (hv : v ∈ e) : ends v ⊆ D := by
    apply pocket_closed maximum two all hm p (fromL e he v hv)
    exact ⟨e,mem_inter.mpr ⟨mem_filter.mpr ⟨sub he,hv⟩,he⟩⟩
  refine ⟨D,triangle_of_twice D dsize (fun e he => size e (sub he)) ?_,sub,?_⟩
  · intro e he v hv
    have eq : incident D v = ends v := by
      ext f
      constructor
      · intro h
        exact mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩
      · intro h
        exact mem_filter.mpr ⟨closed e he v hv h,(mem_filter.mp h).2⟩
    rw [eq]
    exact two v (fromL e he v hv)
  · intro e he outside
    rw [disjoint_left]
    intro v hve hvD
    obtain ⟨f,hf,hvf⟩ := mem_biUnion.mp hvD
    exact outside (closed f hf v hvf (mem_filter.mpr ⟨he,hve⟩))

end SparseTuran.Matching
