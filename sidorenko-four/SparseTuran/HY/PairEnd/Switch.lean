import SparseTuran.HY.PairEnd.Charge

namespace SparseTuran.HY.PairEnd

open Finset Terminal
variable {V : Type*} [DecidableEq V] {H : Hypergraph V}

theorem two_slots {a E D : Finset V} (four : a.card = 4) (apart : Disjoint E D)
    (l : ¬Disjoint a E) (r : ¬Disjoint a D) : (a \ (E∪D)).card ≤ 2 := by
  obtain ⟨x,xa,xe⟩ := not_disjoint_iff.mp l
  obtain ⟨y,ya,yd⟩ := not_disjoint_iff.mp r
  have xy : x ≠ y := fun eq => disjoint_left.mp apart xe (eq.symm ▸ yd)
  have sub : {x,y} ⊆ a ∩ (E∪D) := insert_subset_iff.mpr ⟨mem_inter.mpr ⟨xa,mem_union_left _ xe⟩,
    singleton_subset_iff.mpr (mem_inter.mpr ⟨ya,mem_union_right _ yd⟩)⟩
  have count := card_le_card sub
  simp [xy] at count
  have total := card_sdiff_add_card_inter a (E∪D)
  omega

/-- Both the same-end and the same-side cases reduce to this surgery: delete
one point of each old pair, add the pair on the two remaining points. -/
theorem switch_impossible (fail : MinimalFailure H) {p q r s : V} {a b : Finset V}
    (pq : p ≠ q) (rs : r ≠ s) (apart : Disjoint ({p,q} : Finset V) {r,s})
    (hE : {p,q} ∈ H.edges) (hD : {r,s} ∈ H.edges)
    (ha : a ∈ H.edges) (hb : b ∈ H.edges) (wa : a.card=4) (wb : b.card=4) (ab : a≠b)
    (pencilP : H.pencil p ⊆ {{p,q},{r,s},a,b}) (pencilR : H.pencil r ⊆ {{p,q},{r,s},a,b})
    (touch : ∀ e ∈ ({a,b} : Family V), ¬Disjoint e {p,q} ∧ ¬Disjoint e {r,s})
    (lift : ∀ e ∈ ({a,b} : Family V), (q ∈ e ∨ r ∈ e) ∧ (s ∈ e ∨ p ∈ e)) : False := by
  classical
  let E : Finset V := {p,q}
  let D : Finset V := {r,s}
  let S : Finset V := {p,r}
  let N : Finset V := {q,s}
  let W : Family V := {a,b}
  let R : Family V := {E,D}
  let O := W∪R
  have sep (i j : V) (hi : i∈E) (hj : j∈D) : i ≠ j :=
    fun eq => disjoint_left.mp apart hi (eq.symm ▸ hj)
  have pr := sep p r (by simp [E]) (by simp [D])
  have qr := sep q r (by simp [E]) (by simp [D])
  have ps := sep p s (by simp [E]) (by simp [D])
  have qs := sep q s (by simp [E]) (by simp [D])
  have cardE : E.card = 2 := by simp [E,pq]
  have cardD : D.card = 2 := by simp [D,rs]
  have ed : E ≠ D := fun eq => disjoint_left.mp apart (show p∈E by simp [E]) (show p∈D from eq ▸ (show p∈E by simp [E]))
  have co : O = {E,D,a,b} := by ext e; simp [O,W,R]; tauto
  have sub : O ⊆ H.edges := by
    rw [co]
    exact insert_subset_iff.mpr ⟨hE,insert_subset_iff.mpr ⟨hD,insert_subset_iff.mpr
      ⟨ha,singleton_subset_iff.mpr hb⟩⟩⟩
  have within : S ⊆ H.vertices := insert_subset_iff.mpr ⟨H.contained _ hE (mem_insert_self ..),
    singleton_subset_iff.mpr (H.contained _ hD (mem_insert_self ..))⟩
  have oldP : H.pencil p ⊆ O := co.symm ▸ pencilP
  have oldR : H.pencil r ⊆ O := co.symm ▸ pencilR
  let k : Patch H := {
    vertices := S,old := O,add := {N},within := within,oldSub := sub
    keepSupported := by
      intro e he
      rw [disjoint_left]
      intro v ve hv
      obtain ⟨eh,out⟩ := mem_sdiff.mp he
      rcases mem_insert.mp hv with rfl|hv
      · exact out (oldP (mem_filter.mpr ⟨eh,ve⟩))
      · obtain rfl := mem_singleton.mp hv
        exact out (oldR (mem_filter.mpr ⟨eh,ve⟩))
    addSupported := by
      intro e he z hz
      obtain rfl := mem_singleton.mp he
      rcases mem_insert.mp hz with rfl|hv
      · exact mem_sdiff.mpr ⟨H.contained E hE (by simp [E]),by simp [S,pq.symm,qr]⟩
      · obtain rfl := mem_singleton.mp hv
        exact mem_sdiff.mpr ⟨H.contained D hD (by simp [D]),by simp [S,ps.symm,rs.symm]⟩
    addNonempty := by intro e he; exact (mem_singleton.mp he).symm ▸ insert_nonempty q _ }
  have inOE : E ∈ O := by simp [co]
  have inOD : D ∈ O := by simp [co]
  have admiss := k.admissible fail.admissible (by
    intro e he; obtain rfl := mem_singleton.mp he; simp [N,qs]) (by
    intro v _
    change (({N} : Family V).filter (v ∈ ·)).card ≤ (O.filter (v ∈ ·)).card
    by_cases vn : v ∈ N
    · rw [filter_singleton,if_pos vn,card_singleton]
      apply card_pos.mpr
      rcases mem_insert.mp vn with rfl|hv
      · exact ⟨E,mem_filter.mpr ⟨inOE,by simp [E]⟩⟩
      · obtain rfl := mem_singleton.mp hv; exact ⟨D,mem_filter.mpr ⟨inOD,by simp [D]⟩⟩
    · simp [filter_singleton,vn])
  have trans := k.lift (k:=1) (by
    intro T ht
    obtain ⟨z,hz,zt⟩ := ht N (mem_singleton_self _)
    have take (y t : V) (seen : y ∈ T) (te : t∈E ∨ y∈E) (td : t∈D ∨ y∈D)
        (hit : ∀ d ∈ W, t ∈ d ∨ y ∈ d) : ∃ U : Finset V, U.card≤1 ∧ Hits O (T∪U) := by
      refine ⟨{t},by simp,?_⟩
      intro e he
      have pick (d : Finset V) (h : t∈d ∨ y∈d) : ∃ v∈d, v ∈ T∪{t} :=
        h.elim (fun m => ⟨t,m,by simp⟩) (fun m => ⟨y,m,mem_union_left _ seen⟩)
      rcases mem_union.mp he with mw|mr
      · exact pick e (hit e mw)
      rcases mem_insert.mp mr with rfl|eq
      · exact pick E te
      · exact (mem_singleton.mp eq).symm ▸ pick D td
    rcases mem_insert.mp hz with eq|eq
    · exact take q r (eq ▸ zt) (Or.inr (by simp [E])) (Or.inl (by simp [D]))
        (fun d hd => (lift d hd).1.symm)
    · exact take s p (mem_singleton.mp eq ▸ zt) (Or.inl (by simp [E])) (Or.inr (by simp [D]))
        (fun d hd => (lift d hd).2.symm))
  have corr := correction_slots (K:=k.graph) fail W R {N} rfl (by
    intro d hd
    rcases mem_insert.mp hd with rfl|eq
    · exact ⟨hE,cardE⟩
    · exact (mem_singleton.mp eq).symm ▸ ⟨hD,cardD⟩)
  have supp : support R = E∪D := by simp [support,R]
  have la := touch a (mem_insert_self ..)
  have lb := touch b (by simp)
  have ba := two_slots wa apart la.1 la.2
  have bb := two_slots wb apart lb.1 lb.2
  change (a \ (E∪D)).card ≤ 2 at ba
  change (b \ (E∪D)).card ≤ 2 at bb
  simp [W,ab,supp] at corr
  have ea : E≠a := fun eq => by rw [eq] at cardE; omega
  have eb : E≠b := fun eq => by rw [eq] at cardE; omega
  have da : D≠a := fun eq => by rw [eq] at cardD; omega
  have db : D≠b := fun eq => by rw [eq] at cardD; omega
  apply k.contradiction fail admiss trans
  · change ({N} : Family V).card < O.card+S.card; simp [S,pr]
  · change 24*1 + edgeSum {N} + _ ≤ 6*S.card + edgeSum O
    simp [co,edgeSum,S,N,qs,pr,ed,ea,eb,da,db,ab,cardE,cardD,wa,wb,edgeWeight]
    omega

end SparseTuran.HY.PairEnd
