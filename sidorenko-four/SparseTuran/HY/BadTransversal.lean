import SparseTuran.HY.Bad

namespace SparseTuran.HY

open Finset
variable {V : Type*} [DecidableEq V]

/-- The two-vertex starting graph has transversal number one. -/
theorem Atom.tau {H : Hypergraph V} (h : Atom H) : H.τ = 1 := by
  obtain ⟨e,he,_,hE⟩ := h
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < e.card)
  have hi : Hits H.edges {x} := by
    intro g hg
    have hg' : g = e := by simpa [hE] using hg
    exact ⟨x,hg' ▸ hx,mem_singleton_self _⟩
  have hu := H.tau_le hi
  obtain ⟨T,_,hT,ht⟩ := H.optimal
  obtain ⟨z,_,hz⟩ := hT e (by simp [hE])
  have hp := card_pos.mpr (show T.Nonempty from ⟨z,hz⟩)
  simp only [card_singleton] at hu
  omega

/-- Either edge expansion increases the minimum transversal by one. -/
theorem Fork.tau {P H : Hypergraph V} {e : Finset V} {x y : V}
    (op : Fork P H e x y) : H.τ = P.τ + 1 := by
  have upper : H.τ ≤ P.τ + 1 := by
    obtain ⟨T,_,hT,ht⟩ := P.optimal
    have hi : Hits H.edges (insert x T) := by
      intro g hg
      rw [op.edges] at hg
      simp only [mem_insert] at hg
      rcases hg with rfl|rfl|rfl|hg
      · exact ⟨x,mem_insert_self ..,mem_insert_self ..⟩
      · exact ⟨x,mem_insert_self ..,mem_insert_self ..⟩
      · obtain ⟨z,hz,zt⟩ := hT e op.member
        exact ⟨z,mem_insert_of_mem hz,mem_insert_of_mem zt⟩
      · obtain ⟨z,hz,zt⟩ := hT _ (mem_of_mem_erase hg)
        exact ⟨z,hz,mem_insert_of_mem zt⟩
    exact (H.tau_le hi).trans (ht ▸ card_insert_le x T)
  obtain ⟨T,_,hT,ht⟩ := H.optimal
  have old {g : Finset V} (hm : g ∈ P.edges) (ne : g ≠ e) :
      ∃ z ∈ g, z ∈ T := hT g (by rw [op.edges]; simp [ne,hm])
  have clean {g : Finset V} (hm : g ∈ P.edges) {z : V} (hz : z ∈ g) : z ≠ x ∧ z ≠ y := by
    have hv := P.contained g hm hz
    exact ⟨fun h => op.left_new (h ▸ hv),fun h => op.right_new (h ▸ hv)⟩
  by_cases mets : ∃ z ∈ e, z ∈ T
  · have hit : Hits P.edges T := by
      intro g hg
      by_cases h : g = e
      · simpa [h] using mets
      · exact old hg h
    obtain ⟨a,ha,at'⟩ := hT {x,y} (by simp [op.edges])
    have ha' : a = x ∨ a = y := by simpa using ha
    have hi : Hits P.edges (T.erase a) := by
      intro g hg
      obtain ⟨z,hz,hzt⟩ := hit g hg
      obtain ⟨zx,zy⟩ := clean hg hz
      exact ⟨z,hz,mem_erase.mpr ⟨ha'.elim (fun eq => eq ▸ zx) (fun eq => eq ▸ zy),hzt⟩⟩
    have hle := P.tau_le hi
    have hc := card_erase_add_one at'
    omega
  · have both (a : V) (h : a = x ∨ a = y) : a ∈ T := by
      have hm : insert a e ∈ H.edges := by rcases h with rfl|rfl <;> simp [op.edges]
      obtain ⟨z,hz,zt⟩ := hT _ hm
      rcases mem_insert.mp hz with rfl|ze
      · exact zt
      · exact (mets ⟨z,ze,zt⟩).elim
    have xt := both x (Or.inl rfl)
    have yt := both y (Or.inr rfl)
    have ytx : y ∈ T.erase x := mem_erase.mpr ⟨op.distinct.symm,yt⟩
    obtain ⟨u,hu⟩ := P.nonempty _ op.member
    have hi : Hits P.edges (insert u ((T.erase x).erase y)) := by
      intro g hg
      by_cases eq : g = e
      · exact ⟨u,eq ▸ hu,mem_insert_self ..⟩
      · obtain ⟨z,hz,zt⟩ := old hg eq
        obtain ⟨zx,zy⟩ := clean hg hz
        exact ⟨z,hz,mem_insert_of_mem (mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,zt⟩⟩)⟩
    have hle := (P.tau_le hi).trans (card_insert_le ..)
    have hx := card_erase_add_one xt
    have hy := card_erase_add_one ytx
    omega

/-- The join can use its fresh point on at most one side of a transversal. -/
theorem Join.tau {P Q H : Hypergraph V} {e f : Finset V} {x : V}
    (op : Join P Q H e f x) : H.τ = P.τ + Q.τ := by
  have upper : H.τ ≤ P.τ + Q.τ := by
    obtain ⟨S,_,hS,hs⟩ := P.optimal
    obtain ⟨T,_,hT,ht⟩ := Q.optimal
    obtain ⟨a,ae,as'⟩ := hS e op.left_mem
    obtain ⟨b,bf,bt⟩ := hT f op.right_mem
    have hi : Hits H.edges (S ∪ T) := by
      intro g hg
      rw [op.edges] at hg
      simp only [mem_insert,mem_union,mem_erase] at hg
      rcases hg with rfl|rfl|rfl|⟨_,hg⟩|⟨_,hg⟩
      · exact ⟨a,mem_union_left _ ae,mem_union_left _ as'⟩
      · exact ⟨a,mem_insert_of_mem ae,mem_union_left _ as'⟩
      · exact ⟨b,mem_insert_of_mem bf,mem_union_right _ bt⟩
      · obtain ⟨z,hz,zt⟩ := hS g hg
        exact ⟨z,hz,mem_union_left _ zt⟩
      · obtain ⟨z,hz,zt⟩ := hT g hg
        exact ⟨z,hz,mem_union_right _ zt⟩
    calc H.τ ≤ (S ∪ T).card := H.tau_le hi
      _ ≤ S.card + T.card := card_union_le ..
      _ = P.τ + Q.τ := by rw [hs,ht]
  obtain ⟨T,_,hT,ht⟩ := H.optimal
  have localBound (G : Hypergraph V) (d : Finset V) (hd : d ∈ G.edges)
      (keep : ∀ z ∈ G.edges, z ≠ d → z ∈ H.edges) :
      G.τ ≤ (T ∩ G.vertices).card + (if Disjoint d T then 1 else 0) := by
    have other {z : Finset V} (hz : z ∈ G.edges) (hne : z ≠ d) :
        ∃ u ∈ z, u ∈ T ∩ G.vertices := by
      obtain ⟨u,uz,ut⟩ := hT z (keep z hz hne)
      exact ⟨u,uz,mem_inter.mpr ⟨ut,G.contained z hz uz⟩⟩
    by_cases h : Disjoint d T
    · obtain ⟨v,hv⟩ := G.nonempty d hd
      have hi : Hits G.edges (insert v (T ∩ G.vertices)) := by
        intro z hz
        by_cases he : z = d
        · exact ⟨v,he ▸ hv,mem_insert_self ..⟩
        · obtain ⟨u,uz,us⟩ := other hz he
          exact ⟨u,uz,mem_insert_of_mem us⟩
      simpa [h] using (G.tau_le hi).trans (card_insert_le ..)
    · have hi : Hits G.edges (T ∩ G.vertices) := by
        intro z hz
        by_cases he : z = d
        · obtain ⟨u,ud,ut⟩ := not_disjoint_iff.mp h
          exact ⟨u,he ▸ ud,mem_inter.mpr ⟨ut,G.contained d hd ud⟩⟩
        · exact other hz he
      simpa [h] using G.tau_le hi
  have hp := localBound P e op.left_mem (fun z hm hn => by rw [op.edges]; simp [hm,hn])
  have hq := localBound Q f op.right_mem (fun z hm hn => by rw [op.edges]; simp [hm,hn])
  let L := T ∩ P.vertices
  let R := T ∩ Q.vertices
  have hd : Disjoint L R := op.apart.mono inter_subset_right inter_subset_right
  have sum := card_union_of_disjoint hd
  have sub : L ∪ R ⊆ T := union_subset inter_subset_left inter_subset_left
  have size := card_le_card sub
  change P.τ ≤ L.card + _ at hp
  change Q.τ ≤ R.card + _ at hq
  have strict (xt : x ∈ T) : L.card + R.card < T.card := by
    have away : x ∉ L ∪ R := fun h => op.fresh (by
      rcases mem_union.mp h with hl|hr
      · exact mem_union_left _ (mem_inter.mp hl).2
      · exact mem_union_right _ (mem_inter.mp hr).2)
    have small : L ∪ R ⊆ T.erase x := by
      intro z hz
      exact mem_erase.mpr ⟨fun eq => away (eq ▸ hz),sub hz⟩
    have hle := card_le_card small
    have hc := card_erase_add_one xt
    omega
  have one : ¬ (Disjoint e T ∧ Disjoint f T) := by
    obtain ⟨z,hz,zt⟩ := hT (e ∪ f) (by simp [op.edges])
    rintro ⟨he,hf⟩
    exact (mem_union.mp hz).elim (fun ze => disjoint_left.mp he ze zt)
      (fun zf => disjoint_left.mp hf zf zt)
  have newPt {d : Finset V} (hd : insert x d ∈ H.edges) (notHit : Disjoint d T) : x ∈ T := by
    obtain ⟨z,hz,zt⟩ := hT _ hd
    rcases mem_insert.mp hz with rfl|zd
    · exact zt
    · exact (disjoint_left.mp notHit zd zt).elim
  by_cases he : Disjoint e T <;> by_cases hf : Disjoint f T
  · exact (one ⟨he,hf⟩).elim
  · have hs := strict (newPt (by simp [op.edges]) he)
    simp [he,hf] at hp hq
    omega
  · have hs := strict (newPt (by simp [op.edges]) hf)
    simp [he,hf] at hp hq
    omega
  · simp [he,hf] at hp hq
    omega

end SparseTuran.HY
