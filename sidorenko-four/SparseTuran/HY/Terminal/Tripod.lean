import SparseTuran.HY.Terminal.Fan

namespace SparseTuran.HY.Terminal

open Finset

variable {V : Type*} [DecidableEq V] {H : Hypergraph V}

theorem patch_correction_add (p : Patch H) (lin : Linear H) (sz : LegalSizes H) :
    2*b0 p.graph + b1 p.graph ≤ 2*p.add.card := by
  classical
  apply correction_at_most
  intro F emb
  by_contra missing
  obtain ⟨sub,B,bad,eq,supp⟩ := emb
  have orig : F ⊆ H.edges := by
    intro e he
    rcases mem_union.mp (sub he) with old|new
    · exact (mem_sdiff.mp old).1
    · exact (missing ⟨e,mem_inter.mpr ⟨he,new⟩⟩).elim
  obtain ⟨d,hd,d2,_⟩ := embedded_linear lin (show Embedded H F from ⟨orig,B,bad,eq,supp⟩)
  have rank := sz d hd
  omega

private theorem inc_two {O : Family V} {U W b : Finset V} (v : V)
    (wb : v ∈ W → b ∈ O ∧ v ∈ b)
    (big : v ∈ U → ∃ a ∈ O, a ≠ b ∧ v ∈ a) :
    (({U,W} : Family V).filter (v ∈ ·)).card ≤ (O.filter (v ∈ ·)).card := by
  by_cases hvU : v ∈ U <;> by_cases hvW : v ∈ W
  · obtain ⟨a,ha,ne,hva⟩ := big hvU
    have sub : {a,b} ⊆ O.filter (v ∈ ·) := insert_subset_iff.mpr
      ⟨mem_filter.mpr ⟨ha,hva⟩,singleton_subset_iff.mpr (mem_filter.mpr (wb hvW))⟩
    have h := card_le_card sub
    have upper := (card_le_card (filter_subset (v ∈ ·) ({U,W} : Family V))).trans
      (card_insert_le U {W})
    simp [ne] at h
    simpa using upper.trans (by simpa using h)
  · obtain ⟨a,ha,_,hva⟩ := big hvU
    have pos := card_pos.mpr (show (O.filter (v ∈ ·)).Nonempty from ⟨a,mem_filter.mpr ⟨ha,hva⟩⟩)
    simpa [filter_insert,filter_singleton,hvU,hvW] using pos
  · have pos := card_pos.mpr (show (O.filter (v ∈ ·)).Nonempty from ⟨b,mem_filter.mpr (wb hvW)⟩)
    simpa [filter_insert,filter_singleton,hvU,hvW] using pos
  · simp [filter_insert,filter_singleton,hvU,hvW]

namespace Fan

variable (f : Fan H)

def tip := univ.map f.point
def strip (i : Fin 3) := f.arm i \ f.tip

theorem strip_size (lin : Linear H) (i : Fin 3) : (f.strip i).card = 2 := by
  have meet : f.arm i ∩ f.tip = {f.point i} := by
    ext v
    exact ⟨fun h => mem_singleton.mpr (f.arm_meets_middle lin i (mem_inter.mp h).1 (mem_inter.mp h).2),
      fun h => by obtain rfl := mem_singleton.mp h; exact mem_inter.mpr ⟨f.in_arm i,f.in_middle i⟩⟩
  have h := card_sdiff_add_card_inter (f.arm i) f.tip
  rw [meet,card_singleton,f.arm_size] at h
  change (f.arm i \ f.tip).card = 2
  omega

theorem disjoint_disposition (fail : MinimalFailure H) (lin : Linear H) (sz : LegalSizes H)
    (degree : ∀ i, H.degree (f.point i) = 2) (d01 : Disjoint (f.arm 0) (f.arm 1)) : False := by
  classical
  let mid := f.tip
  let O : Family V := {mid,f.arm 0,f.arm 1,f.arm 2}
  let big := f.strip 0 ∪ f.strip 1
  let little := f.strip 2
  let N : Family V := {big,little}
  have eq (i : Fin 3) : H.pencil (f.point i) = {mid,f.arm i} :=
    (eq_of_subset_of_card_le (insert_subset_iff.mpr
      ⟨mem_filter.mpr ⟨f.middle,f.in_middle i⟩,singleton_subset_iff.mpr (mem_filter.mp (f.armTriple i)).1⟩)
      (by change H.degree (f.point i) ≤ _; rw [degree]; simp [mid,tip,(f.other i).symm])).symm
  have inOld (i : Fin 3) : f.arm i ∈ O := by fin_cases i <;> simp [O]
  have sub : O ⊆ H.edges := by
    intro e he
    simp only [O,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl
    · exact f.middle
    all_goals exact f.arm_mem _
  have clean (i : Fin 3) : f.strip i ⊆ H.vertices \ mid := by
    intro v hv
    exact mem_sdiff.mpr ⟨H.contained _ (f.arm_mem i) (mem_sdiff.mp hv).1,(mem_sdiff.mp hv).2⟩
  have sbig : big.card = 4 := by
    have dis : Disjoint (f.strip 0) (f.strip 1) := d01.mono sdiff_subset sdiff_subset
    rw [show big = f.strip 0 ∪ f.strip 1 from rfl,
      card_union_of_disjoint dis,f.strip_size lin,f.strip_size lin]
  have slit := f.strip_size lin 2
  change little.card = 2 at slit
  have diff : big ≠ little := fun e => by rw [e] at sbig; omega
  let p : Patch H := {
    vertices := mid, old := O, add := N, within := H.contained _ f.middle, oldSub := sub
    keepSupported := by
      intro e he
      rw [disjoint_left]
      intro v hv vm
      obtain ⟨i,_,rfl⟩ := mem_map.mp vm
      have inside : e ∈ H.pencil (f.point i) := mem_filter.mpr ⟨(mem_sdiff.mp he).1,hv⟩
      rw [eq] at inside
      rcases mem_insert.mp inside with rfl|h
      · exact (mem_sdiff.mp he).2 (mem_insert_self ..)
      · obtain rfl := mem_singleton.mp h
        exact (mem_sdiff.mp he).2 (inOld i)
    addSupported := by
      intro e he
      rcases mem_insert.mp he with rfl|h
      · exact union_subset (clean 0) (clean 1)
      · obtain rfl := mem_singleton.mp h; exact clean 2
    addNonempty := by
      intro e he
      rcases mem_insert.mp he with rfl|h
      · exact card_pos.mp (by omega)
      · obtain rfl := mem_singleton.mp h; exact card_pos.mp (by omega) }
  have adm := p.admissible fail.admissible (by
    intro e he
    rcases mem_insert.mp he with rfl|h
    · omega
    · obtain rfl := mem_singleton.mp h; omega) (by
    intro v _
    apply inc_two (b:=f.arm 2)
    · intro h
      exact ⟨inOld 2,(mem_sdiff.mp h).1⟩
    · intro h
      rcases mem_union.mp h with l|r
      · exact ⟨_,inOld 0,fun eq => (by decide : (0 : Fin 3) ≠ 2) (f.distinct_arms lin eq),(mem_sdiff.mp l).1⟩
      · exact ⟨_,inOld 1,fun eq => (by decide : (1 : Fin 3) ≠ 2) (f.distinct_arms lin eq),(mem_sdiff.mp r).1⟩)
  have lift := p.lift (k := 1) (by
    intro T ht
    obtain ⟨v,hv,vt⟩ := ht big (mem_insert_self ..)
    obtain ⟨w,hw,wt⟩ := ht little (by simp [p,N])
    have two : w ∈ f.arm 2 := (mem_sdiff.mp hw).1
    have take (i j : Fin 3) (pair : i=0 ∧ j=1 ∨ i=1 ∧ j=0) (hit : v ∈ f.arm j) :
        ∃ S : Finset V, S.card ≤ 1 ∧ Hits O (T ∪ S) := by
      refine ⟨{f.point i},by simp,?_⟩
      intro e he
      simp only [O,mem_insert,mem_singleton] at he
      have s : f.point i ∈ T∪{f.point i} := by simp
      have m : ∃ x ∈ mid, x ∈ T ∪ {f.point i} := ⟨_,f.in_middle i,s⟩
      have a : ∃ x ∈ f.arm i, x ∈ T ∪ {f.point i} := ⟨_,f.in_arm i,s⟩
      have b : ∃ x ∈ f.arm j, x ∈ T ∪ {f.point i} := ⟨v,hit,mem_union_left _ vt⟩
      have c : ∃ x ∈ f.arm 2, x ∈ T ∪ {f.point i} := ⟨w,two,mem_union_left _ wt⟩
      rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he with rfl|rfl|rfl|rfl <;> assumption
    rcases mem_union.mp hv with l|r
    · exact take 1 0 (Or.inr ⟨rfl,rfl⟩) (mem_sdiff.mp l).1
    · exact take 0 1 (Or.inl ⟨rfl,rfl⟩) (mem_sdiff.mp r).1)
  have distinct (i j : Fin 3) (n : i ≠ j) : f.arm i ≠ f.arm j := fun h => n (f.distinct_arms lin h)
  have four : O.card = 4 := by
    simp [O,mid,tip,(f.other 0).symm,(f.other 1).symm,(f.other 2).symm,
      distinct 0 1 (by decide),distinct 0 2 (by decide),distinct 1 2 (by decide)]
  have nN : N.card = 2 := by simp [N,diff]
  have nM : mid.card = 3 := by simp [mid,tip]
  have wO : edgeSum O = 24 := by
    unfold edgeSum
    rw [sum_const_nat (show ∀ e ∈ O, edgeWeight e.card = 6 by
      intro e he
      simp only [O,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl|rfl|rfl <;> simp [edgeWeight,nM,f.arm_size]),four]
  have wN : edgeSum N = 14 := by
    simp [N,edgeSum,diff,edgeWeight,sbig,slit]
  have corr := patch_correction_add p lin sz
  change 2*b0 p.graph + b1 p.graph ≤ 2*N.card at corr
  apply p.contradiction fail adm lift
  · change N.card < O.card + mid.card; omega
  · change 24*1 + edgeSum N + _ ≤ 6*mid.card + edgeSum O
    omega

end Fan
end SparseTuran.HY.Terminal
