import SparseTuran.HY.Components

namespace SparseTuran.HY

open Finset
variable {V : Type*} [DecidableEq V]

/-- The original pairs in a construction of a bad graph. Step (A) marks its
pair, a fork preserves marks, and a join combines disjoint sets of marks. -/
inductive Rooted : Hypergraph V → Family V → Prop
  | atom {H : Hypergraph V} {e : Finset V} : e.card = 2 → H.vertices = e → H.edges = {e} →
      Rooted H {e}
  | fork {P H : Hypergraph V} {L : Family V} {e x y} : Rooted P L → Fork P H e x y → Rooted H L
  | join {P Q H : Hypergraph V} {L R : Family V} {e f x} : Rooted P L → Rooted Q R →
      Join P Q H e f x → Rooted H (L ∪ R)

theorem Rooted.bad {H : Hypergraph V} {L : Family V} (h : Rooted H L) : Bad H := by
  induction h with
  | atom hc hv he => exact .atom ⟨_,hc,hv,he⟩
  | fork _ op ih => exact .fork ih op
  | join _ _ op ihp ihq => exact .join ihp ihq op

theorem Bad.rooted {H : Hypergraph V} (h : Bad H) : ∃ L, Rooted H L := by
  induction h with
  | atom ha => obtain ⟨e,hc,hv,he⟩ := ha; exact ⟨{e},.atom hc hv he⟩
  | fork _ op ih => obtain ⟨L,hL⟩ := ih; exact ⟨L,.fork hL op⟩
  | join _ _ op ip iq => obtain ⟨L,hL⟩ := ip; obtain ⟨R,hR⟩ := iq; exact ⟨L∪R,.join hL hR op⟩

theorem Rooted.pair {H : Hypergraph V} {L : Family V} (h : Rooted H L) :
    ∀ e ∈ L, e.card = 2 ∧ e ⊆ H.vertices := by
  induction h with
  | atom hc hv he =>
    intro z hz
    rw [mem_singleton] at hz
    subst z
    exact ⟨hc,hv ▸ Subset.rfl⟩
  | fork _ op ih =>
    intro z hz
    obtain ⟨c,sub⟩ := ih z hz
    exact ⟨c,fun _ h => op.vertices ▸ mem_insert_of_mem (mem_insert_of_mem (sub h))⟩
  | join _ _ op ip iq =>
    intro z hz
    rcases mem_union.mp hz with l|r
    · obtain ⟨c,sub⟩ := ip z l
      exact ⟨c,fun _ h => op.vertices ▸ mem_insert_of_mem (mem_union_left _ (sub h))⟩
    · obtain ⟨c,sub⟩ := iq z r
      exact ⟨c,fun _ h => op.vertices ▸ mem_insert_of_mem (mem_union_right _ (sub h))⟩

/-- Lemma 9(iv). The original pairs in any derivation are disjoint. -/
theorem Rooted.apart {H : Hypergraph V} {L : Family V} (h : Rooted H L) :
    ∀ e ∈ L, ∀ f ∈ L, e ≠ f → Disjoint e f := by
  induction h with
  | atom hc hv he => simp
  | fork _ _ ih => exact ih
  | join hp hq op ip iq =>
    intro e he f hf hn
    rcases mem_union.mp he with ep|eq <;> rcases mem_union.mp hf with fp|fq
    · exact ip e ep f fp hn
    · exact op.apart.mono (hp.pair e ep).2 (hq.pair f fq).2
    · exact op.apart.symm.mono (hq.pair e eq).2 (hp.pair f fp).2
    · exact iq e eq f fq hn

/-- A prescribed subset is contained in a minimum transversal. -/
def Fits (H : Hypergraph V) (A : Finset V) : Prop :=
  ∃ T : Finset V, Hits H.edges T ∧ T.card ≤ H.τ ∧ A ⊆ T

omit [DecidableEq V] in
lemma Fits.mono {H : Hypergraph V} {A B : Finset V} (h : Fits H B) (sub : A ⊆ B) : Fits H A := by
  obtain ⟨T,hit,ht,st⟩ := h
  exact ⟨T,hit,ht,sub.trans st⟩

lemma Bad.fits_single {H : Hypergraph V} (h : Bad H) {x : V} (hx : x ∈ H.vertices) : Fits H {x} := by
  obtain ⟨e,he,xe⟩ := h.on_edge _ hx
  obtain ⟨T,_,hit,ht,xt⟩ := h.critical.optimal_through he xe
  exact ⟨T,hit,ht.le,singleton_subset_iff.mpr xt⟩

private lemma fork_hits {P H : Hypergraph V} {e : Finset V} {x y z : V}
    (op : Fork P H e x y) (nz : z = x ∨ z = y) {T : Finset V} (hit : Hits P.edges T) :
    Hits H.edges (insert z T) := by
  intro g hg
  rw [op.edges] at hg
  simp only [mem_insert,mem_erase] at hg
  rcases hg with rfl|rfl|rfl|⟨_,hg⟩
  · exact ⟨z,by rcases nz with rfl|rfl <;> simp,mem_insert_self ..⟩
  · obtain ⟨v,ve,vt⟩ := hit _ op.member
    exact ⟨v,mem_insert_of_mem ve,mem_insert_of_mem vt⟩
  · obtain ⟨v,ve,vt⟩ := hit _ op.member
    exact ⟨v,mem_insert_of_mem ve,mem_insert_of_mem vt⟩
  · obtain ⟨v,ve,vt⟩ := hit _ hg
    exact ⟨v,ve,mem_insert_of_mem vt⟩

lemma Fork.fits_extend {P H : Hypergraph V} {e A : Finset V} {x y z : V}
    (op : Fork P H e x y) (nz : z = x ∨ z = y) (fit : Fits P A) : Fits H (insert z A) := by
  obtain ⟨T,hT,sz,sub⟩ := fit
  refine ⟨insert z T,fork_hits op nz hT,?_,insert_subset_insert _ sub⟩
  rw [op.tau]
  exact (card_insert_le ..).trans (by omega)

lemma Fork.fits_fresh_pair {P H : Hypergraph V} {e : Finset V} {x y : V}
    (op : Fork P H e x y) (hp : Bad P) : Fits H {x,y} := by
  obtain ⟨T,hT,tc⟩ := hp.critical e op.member
  let U := insert x (insert y T)
  have hU : Hits H.edges U := by
    intro d hd
    rw [op.edges] at hd
    simp only [mem_insert,mem_erase] at hd
    rcases hd with rfl|rfl|rfl|⟨ne,hd⟩
    · exact ⟨x,by simp,by simp [U]⟩
    · exact ⟨x,by simp,by simp [U]⟩
    · exact ⟨y,by simp,by simp [U]⟩
    · obtain ⟨v,vd,vt⟩ := hT _ hd ne
      exact ⟨v,vd,mem_insert_of_mem (mem_insert_of_mem vt)⟩
  refine ⟨U,hU,?_,insert_subset (mem_insert_self ..) (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_self ..)))⟩
  have c1 := card_insert_le x (insert y T)
  have c2 := card_insert_le y T
  change (insert x (insert y T)).card ≤ H.τ
  rw [op.tau]; omega

omit [DecidableEq V] in
lemma fits_empty (H : Hypergraph V) : Fits H ∅ := by
  obtain ⟨T,_,ht,tc⟩ := H.optimal
  exact ⟨T,ht,tc.le,empty_subset _⟩

lemma Join.fits_merge {P Q H : Hypergraph V} {e f A B : Finset V} {x : V}
    (op : Join P Q H e f x) (left : Fits P A) (right : Fits Q B) : Fits H (A ∪ B) := by
  obtain ⟨S,hs,sc,asub⟩ := left
  obtain ⟨T,ht,tc,bsub⟩ := right
  obtain ⟨a,ae,as'⟩ := hs e op.left_mem
  obtain ⟨b,bf,bt⟩ := ht f op.right_mem
  refine ⟨S ∪ T,?_,?_,union_subset_union asub bsub⟩
  · intro g hg
    simp only [op.edges,mem_insert,mem_union,mem_erase] at hg
    rcases hg with rfl|rfl|rfl|⟨_,hp⟩|⟨_,hq⟩
    · exact ⟨a,mem_union_left _ ae,mem_union_left _ as'⟩
    · exact ⟨a,mem_insert_of_mem ae,mem_union_left _ as'⟩
    · exact ⟨b,mem_insert_of_mem bf,mem_union_right _ bt⟩
    · obtain ⟨z,ze,zs⟩ := hs _ hp
      exact ⟨z,ze,mem_union_left _ zs⟩
    · obtain ⟨z,ze,zt⟩ := ht _ hq
      exact ⟨z,ze,mem_union_right _ zt⟩
  · rw [op.tau]
    exact (card_union_le ..).trans (Nat.add_le_add sc tc)

lemma Join.opposite {P Q H : Hypergraph V} {e f : Finset V} {x : V}
    (op : Join P Q H e f x) : Join Q P H f e x := by
  refine ⟨op.apart.symm,op.right_mem,op.left_mem,op.right_size,op.left_size,?_,?_,?_⟩
  · simpa only [union_comm Q.vertices P.vertices] using op.fresh
  · simpa only [union_comm Q.vertices P.vertices] using op.vertices
  · rw [op.edges,union_comm f e,union_comm (Q.edges.erase f) (P.edges.erase e),
      insert_comm (insert x f) (insert x e)]

lemma Join.fits_new {P Q H : Hypergraph V} {e f A : Finset V} {x : V}
    (op : Join P Q H e f x) (fit : Fits P A) (bq : Bad Q) : Fits H (insert x A) := by
  obtain ⟨S,hs,sc,asub⟩ := fit
  obtain ⟨T,ht,tc⟩ := bq.critical f op.right_mem
  obtain ⟨a,ae,as'⟩ := hs e op.left_mem
  let U := insert x (S ∪ T)
  refine ⟨U,?_,?_,insert_subset_insert _ (asub.trans subset_union_left)⟩
  · intro g hg
    simp only [op.edges,mem_insert,mem_union,mem_erase] at hg
    rcases hg with rfl|rfl|rfl|⟨_,hp⟩|⟨ne,hq⟩
    · exact ⟨a,mem_union_left _ ae,mem_insert_of_mem (mem_union_left _ as')⟩
    · exact ⟨x,mem_insert_self ..,mem_insert_self ..⟩
    · exact ⟨x,mem_insert_self ..,mem_insert_self ..⟩
    · obtain ⟨z,ze,zs⟩ := hs _ hp
      exact ⟨z,ze,mem_insert_of_mem (mem_union_left _ zs)⟩
    · obtain ⟨z,ze,zt⟩ := ht _ hq ne
      exact ⟨z,ze,mem_insert_of_mem (mem_union_right _ zt)⟩
  · change (insert x (S ∪ T)).card ≤ H.τ
    have h1 := card_insert_le x (S ∪ T)
    have h2 := card_union_le S T
    rw [op.tau]; omega

/-- The implication of Lemma 9(vii) needed in the boundary analysis. -/
theorem Rooted.fits_pair {H : Hypergraph V} {L : Family V} (h : Rooted H L) :
    ∀ a ∈ H.vertices, ∀ b ∈ H.vertices, ({a,b} : Finset V) ∉ L → Fits H {a,b} := by
  induction h with
  | @atom H e hc hv he =>
    intro a ha b hb avoid
    by_cases ab : a = b
    · simpa [ab] using (Bad.atom ⟨e,hc,hv,he⟩).fits_single hb
    · have sub : ({a,b} : Finset V) ⊆ e := insert_subset (hv ▸ ha) (singleton_subset_iff.mpr (hv ▸ hb))
      have eq := eq_of_subset_of_card_le sub (by simp [hc,ab])
      exact (avoid (by simp [eq])).elim
  | @fork P H L e x y hp op ih =>
    intro a ha b hb avoid
    have loc {v : V} (vH : v ∈ H.vertices) : v = x ∨ v = y ∨ v ∈ P.vertices := by
      simpa only [op.vertices,mem_insert] using vH
    by_cases ab : a = b
    · simpa [ab] using (Bad.fork hp.bad op).fits_single hb
    have oldNew (z u : V) (nz : z = x ∨ z = y) (hu : u ∈ P.vertices) : Fits H {z,u} :=
      op.fits_extend nz (hp.bad.fits_single hu)
    rcases loc ha with ax|ay|pa <;> rcases loc hb with bx|by'|pb
    · exact (ab (ax.trans bx.symm)).elim
    · simpa [ax,by'] using op.fits_fresh_pair hp.bad
    · exact oldNew a b (Or.inl ax) pb
    · simpa [ay,bx,pair_comm] using op.fits_fresh_pair hp.bad
    · exact (ab (ay.trans by'.symm)).elim
    · exact oldNew a b (Or.inr ay) pb
    · simpa [pair_comm a b] using oldNew b a (Or.inl bx) pa
    · simpa [pair_comm a b] using oldNew b a (Or.inr by') pa
    · exact (op.fits_extend (Or.inl rfl) (ih a pa b pb avoid)).mono (subset_insert ..)
  | @join P Q H L R e f x hp hq op ip iq =>
    intro a ha b hb avoid
    have loc {v : V} (vH : v ∈ H.vertices) : v = x ∨ v ∈ P.vertices ∨ v ∈ Q.vertices := by
      simpa only [op.vertices,mem_insert,mem_union] using vH
    rcases loc ha with ax|pa|qa <;> rcases loc hb with bx|pb|qb
    · simpa [ax,bx] using (Bad.join hp.bad hq.bad op).fits_single hb
    · simpa [ax] using op.fits_new (hp.bad.fits_single pb) hq.bad
    · simpa [ax] using op.opposite.fits_new (hq.bad.fits_single qb) hp.bad
    · simpa [bx,pair_comm] using op.fits_new (hp.bad.fits_single pa) hq.bad
    · simpa using op.fits_merge (ip a pa b pb (fun hh => avoid (mem_union_left _ hh))) (fits_empty Q)
    · simpa using op.fits_merge (hp.bad.fits_single pa) (hq.bad.fits_single qb)
    · simpa [bx,pair_comm] using op.opposite.fits_new (hq.bad.fits_single qa) hp.bad
    · simpa [pair_comm] using op.fits_merge (hp.bad.fits_single pb) (hq.bad.fits_single qa)
    · simpa using op.fits_merge (fits_empty P) (iq a qa b qb (fun hh => avoid (mem_union_right _ hh)))

end SparseTuran.HY
