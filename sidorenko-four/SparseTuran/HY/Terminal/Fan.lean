import SparseTuran.HY.Terminal.K4

namespace SparseTuran.HY.Terminal

open Finset

variable {V : Type*} [DecidableEq V]

/-- Three other triples through the three distinct points of a middle triple. -/
structure Fan (H : Hypergraph V) where
  point : Fin 3 ↪ V
  arm : Fin 3 → Finset V
  middle : univ.map point ∈ H.edges
  armTriple : ∀ i, arm i ∈ triples H (point i)
  other : ∀ i, arm i ≠ univ.map point

theorem fan_of_triple {H : Hypergraph V} (e : Finset V) (he : e ∈ H.edges) (three : e.card = 3)
    (double : ∀ v ∈ e, (triples H v).card = 2) :
    ∃ f : Fan H, univ.map f.point = e := by
  classical
  let equiv := (Fintype.equivFinOfCardEq (α := e) (show Fintype.card e = 3 by simpa using three)).symm
  let p : Fin 3 ↪ V := equiv.toEmbedding.trans (Function.Embedding.subtype _)
  have eq : univ.map p = e := by
    ext x
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact (equiv i).property
    · intro h
      exact mem_map.mpr ⟨equiv.symm ⟨x,h⟩,mem_univ _,by simp [p]⟩
  have find (i : Fin 3) : ∃ a ∈ triples H (p i), a ≠ univ.map p := by
    have pi : p i ∈ e := eq ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
    have t : e ∈ triples H (p i) := mem_filter.mpr ⟨mem_filter.mpr ⟨he,pi⟩,three⟩
    have pos := card_erase_add_one t
    rw [double _ pi] at pos
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < ((triples H (p i)).erase e).card by omega)
    exact ⟨a,(mem_erase.mp ha).2,eq.symm ▸ (mem_erase.mp ha).1⟩
  choose a mem ne using find
  exact ⟨⟨p,a,eq.symm ▸ he,mem,ne⟩,eq⟩

namespace Fan

variable {H : Hypergraph V} (f : Fan H)

theorem in_middle (i : Fin 3) : f.point i ∈ univ.map f.point := mem_map.mpr ⟨i,mem_univ _,rfl⟩
theorem in_arm (i : Fin 3) : f.point i ∈ f.arm i := (mem_filter.mp (mem_filter.mp (f.armTriple i)).1).2
theorem arm_mem (i : Fin 3) : f.arm i ∈ H.edges := (mem_filter.mp (mem_filter.mp (f.armTriple i)).1).1
theorem arm_size (i : Fin 3) : (f.arm i).card = 3 := (mem_filter.mp (f.armTriple i)).2

theorem arm_meets_middle (lin : Linear H) (i : Fin 3) {v : V}
    (va : v ∈ f.arm i) (vm : v ∈ univ.map f.point) : v = f.point i := by
  by_contra ne
  exact f.other i (unique_edge lin (f.arm_mem i) f.middle ne va vm (f.in_arm i) (f.in_middle i))

theorem distinct_arms (lin : Linear H) : Function.Injective f.arm := by
  intro i j same
  apply f.point.injective
  exact f.arm_meets_middle lin j (same ▸ f.in_arm i) (f.in_middle i)

theorem mutual_of_terminal (failure : MinimalFailure H) (lin : Linear H)
    (sz : LegalSizes H) (types : TerminalType H) (i j : Fin 3) (ij : i ≠ j) :
    (f.arm i ∩ f.arm j).Nonempty := by
  classical
  let mid := univ.map f.point
  have size : mid.card = 3 := by simp [mid]
  have ti (k : Fin 3) : mid ∈ triples H (f.point k) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨f.middle,f.in_middle k⟩,size⟩
  have jv := H.contained _ f.middle (f.in_middle j)
  obtain ⟨t,qc⟩ := types _ jv
  obtain ⟨q,eq⟩ := card_eq_one.mp qc
  have qmem : q ∈ quads H (f.point j) := by simp [eq]
  obtain ⟨qp,q4⟩ := mem_filter.mp qmem
  have qh := (mem_filter.mp qp).1
  have i3 := f.arm_size i
  have iq : f.arm i ≠ q := fun e => by rw [e] at i3; omega
  have thin := lin (f.arm i) (f.arm_mem i) q qh iq
  have existsx : ∃ x ∈ (f.arm i).erase (f.point i), x ∉ q := by
    by_contra! h
    have sub : (f.arm i).erase (f.point i) ⊆ f.arm i ∩ q :=
      fun v hv => mem_inter.mpr ⟨(mem_erase.mp hv).2,h v hv⟩
    have low := card_le_card sub
    rw [card_erase_of_mem (f.in_arm i),i3] at low
    omega
  obtain ⟨x,xmem,xq⟩ := existsx
  obtain ⟨xn,xa⟩ := mem_erase.mp xmem
  obtain ⟨g,gh,xg,jg⟩ := adjacent_across_triples failure lin sz types (f.armTriple i) (ti i)
    (f.other i) xa (f.in_middle j) xn (fun e => ij (f.point.injective e).symm)
  have gneq : g ≠ mid := fun e => xn (f.arm_meets_middle lin i xa (show x ∈ mid from e ▸ xg))
  have is3 : g.card = 3 := by
    rcases sz g gh with g3|g4
    · exact g3
    · have memq : g ∈ quads H (f.point j) := mem_filter.mpr ⟨mem_filter.mpr ⟨gh,jg⟩,g4⟩
      rw [eq,mem_singleton] at memq
      exact (xq (memq ▸ xg)).elim
  have tt : triples H (f.point j) = {f.arm j,mid} := (eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨f.armTriple j,singleton_subset_iff.mpr (ti j)⟩)
    (by rw [t]; exact (by simp [mid,f.other j]))).symm
  have gmem : g ∈ triples H (f.point j) := mem_filter.mpr ⟨mem_filter.mpr ⟨gh,jg⟩,is3⟩
  rw [tt] at gmem
  have ga := (mem_insert.mp gmem).resolve_right (fun h => gneq (mem_singleton.mp h))
  exact ⟨x,mem_inter.mpr ⟨xa,ga ▸ xg⟩⟩

end Fan
end SparseTuran.HY.Terminal
