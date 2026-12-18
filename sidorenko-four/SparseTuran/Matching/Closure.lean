import SparseTuran.Matching.Pocket

namespace SparseTuran.Matching

open Finset

variable {A V : Type*} [DecidableEq A] [DecidableEq V]
variable {L M : Finset A} {ends : A → Finset V}

omit [DecidableEq V] in
private theorem indexed_exchange (hM : Maximum L ends M)
    (del : Finset A) (hd : del ⊆ M) {n : ℕ} (add : Fin n → A)
    (ok : ∀ i, add i ∈ L) (nonempty : ∀ i, (ends (add i)).Nonempty)
    (apart : ∀ i j, i ≠ j → Disjoint (ends (add i)) (ends (add j)))
    (rest : ∀ i, ∀ c ∈ M \ del, Disjoint (ends (add i)) (ends c)) :
    n ≤ del.card := by
  let ins := univ.image add
  have inj : Function.Injective add := by
    intro i j eq
    by_contra ne
    obtain ⟨x,hx⟩ := nonempty i
    exact disjoint_left.mp (apart i j ne) hx (eq ▸ hx)
  have h := exchange_bound hM del ins hd (by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact ok i) (by
    intro a ha b hb ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact apart i j (fun eq => ne (congrArg add eq))) (by
    rw [disjoint_left]
    intro a ha hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨x,hx⟩ := nonempty i
    exact disjoint_left.mp (rest i _ hm) hx hx) (by
    intro a ha c hc
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact rest i c hc)
  simpa [ins,card_image_of_injective _ inj] using h

theorem no_between_pockets (hM : Maximum L ends M) (two : ∀ a ∈ L, (ends a).card = 2)
    {m k a : A} {w z x y : V} (hm : m ∈ M) (hk : k ∈ M) (ne : m ≠ k)
    (p : Pocket L M ends m w) (p' : Pocket L M ends k z)
    (ha : a ∈ L) (eq : ends a = {x,y}) (hx : x ∈ ends m) (hy : y ∈ ends k) : False := by
  obtain ⟨x',nx,ex⟩ := other_corner (two m (hM.sub hm)) hx
  obtain ⟨y',ny,ey⟩ := other_corner (two k (hM.sub hk)) hy
  have hx' : x' ∈ ends m := by simp [ex]
  have hy' : y' ∈ ends k := by simp [ey]
  obtain ⟨b,hb,eb⟩ := p.arms x' hx'
  obtain ⟨c,hc,ec⟩ := p'.arms y' hy'
  have part (i : V) (hi : i ∈ ends m) (j : V) (hj : j ∈ ends k) : i ≠ j :=
    fun e => disjoint_left.mp (hM.dis hm hk ne) hi (e ▸ hj)
  have fresh (o : V) (ho : o ∉ covered ends M) (j : V) (hj : j ∈ covered ends M) : j ≠ o :=
    fun e => ho (e ▸ hj)
  have diff := pocket_vertices_distinct hM two hm hk ne p p'
  have dxy := part x hx y hy
  have dxy' := part x hx y' hy'
  have dx'y := part x' hx' y hy
  have dx'y' := part x' hx' y' hy'
  have dxw := fresh w p.fresh x (ends_covered hm hx)
  have dxz := fresh z p'.fresh x (ends_covered hm hx)
  have dx'w := fresh w p.fresh x' (ends_covered hm hx')
  have dx'z := fresh z p'.fresh x' (ends_covered hm hx')
  have dyw := fresh w p.fresh y (ends_covered hk hy)
  have dyz := fresh z p'.fresh y (ends_covered hk hy)
  have dy'w := fresh w p.fresh y' (ends_covered hk hy')
  have dy'z := fresh z p'.fresh y' (ends_covered hk hy')
  let add : Fin 3 → A := ![a,b,c]
  have pair (i j : Fin 3) (hn : i ≠ j) : Disjoint (ends (add i)) (ends (add j)) := by
    fin_cases i <;> fin_cases j <;>
      simp_all [add,Finset.disjoint_left,eq,eb,ec] <;> aesop
  have bound := indexed_exchange hM {m,k} (insert_subset_iff.mpr
      ⟨hm,singleton_subset_iff.mpr hk⟩) add (by intro i; fin_cases i <;> simp [add,ha,hb,hc])
    (by intro i; fin_cases i <;> simp [add,eq,eb,ec]) pair (by
      intro i d hd
      obtain ⟨hdM,notDel⟩ := mem_sdiff.mp hd
      have dm : d ≠ m := fun e => notDel (by simp [e])
      have dk : d ≠ k := fun e => notDel (by simp [e])
      have missM := disjoint_left.mp (hM.dis hm hdM dm.symm)
      have missK := disjoint_left.mp (hM.dis hk hdM dk.symm)
      have hx₀ := missM hx
      have hx₁ := missM hx'
      have hy₀ := missK hy
      have hy₁ := missK hy'
      have hw : w ∉ ends d := fun h => p.fresh (ends_covered hdM h)
      have hz : z ∉ ends d := fun h => p'.fresh (ends_covered hdM h)
      fin_cases i <;> simp_all [add,disjoint_left,eq,eb,ec])
  simp [ne] at bound

/-- Every link incident to the three vertices in a tight matching pocket has
both endpoints there. -/
theorem pocket_closed (hM : Maximum L ends M) (two : ∀ a ∈ L, (ends a).card = 2)
    (all : ∀ k ∈ M, ∃ z, Pocket L M ends k z) {m : A} {w : V}
    (hm : m ∈ M) (p : Pocket L M ends m w) {a : A} (ha : a ∈ L)
    (touch : (ends a ∩ insert w (ends m)).Nonempty) : ends a ⊆ insert w (ends m) := by
  have outside (hw : w ∈ ends a) : ends a ⊆ insert w (ends m) := by
    have he : a ∈ external L M ends m := p.external_eq.symm ▸
      (show a ∈ linksAt L ends w from mem_filter.mpr ⟨ha,hw⟩)
    obtain ⟨x,hx,y,_,eq⟩ := crossing_endpoints two hm he
    have wy : w = y := by
      rw [eq] at hw
      rcases mem_insert.mp hw with h|h
      · exact (p.fresh (h.symm ▸ ends_covered hm hx)).elim
      · exact mem_singleton.mp h
    rw [eq,← wy]
    exact insert_subset_iff.mpr ⟨mem_insert_of_mem hx,singleton_subset_iff.mpr (mem_insert_self ..)⟩
  obtain ⟨x,hx⟩ := touch
  have ⟨hxa,hx'⟩ := mem_inter.mp hx
  rcases mem_insert.mp hx' with rfl|hxm
  · exact outside hxa
  obtain ⟨y,ne,eq⟩ := other_corner (two a ha) hxa
  by_cases hy : y ∈ covered ends M
  · obtain ⟨k,hk,hyk⟩ := mem_biUnion.mp hy
    by_cases same : m = k
    · rw [eq,same]
      exact insert_subset_iff.mpr ⟨mem_insert_of_mem (same ▸ hxm),
        singleton_subset_iff.mpr (mem_insert_of_mem hyk)⟩
    obtain ⟨z,p'⟩ := all k hk
    exact (no_between_pockets hM two hm hk same p p' ha eq hxm hyk).elim
  · have single : ends a ∩ covered ends M = {x} := by
      ext v
      rw [eq]
      simp only [mem_inter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨rfl|rfl,h⟩
        · rfl
        · exact (hy h).elim
      · rintro rfl
        exact ⟨Or.inl rfl,ends_covered hm hxm⟩
    have he : a ∈ external L M ends m := mem_filter.mpr
      ⟨mem_filter.mpr ⟨ha,by rw [single,card_singleton]⟩,x,mem_inter.mpr ⟨hxa,hxm⟩⟩
    have atw : a ∈ linksAt L ends w := p.external_eq ▸ he
    exact outside (mem_filter.mp atw).2

end SparseTuran.Matching
