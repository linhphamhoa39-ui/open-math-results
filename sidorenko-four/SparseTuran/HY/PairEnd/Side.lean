import SparseTuran.HY.PairEnd.Switch
import SparseTuran.HY.Middle.TwoDegree

namespace SparseTuran.HY.PairEnd

open Finset Terminal
variable {V : Type*} [DecidableEq V] {H : Hypergraph V}

theorem x_on (s : PairEnd H) : s.x ∈ s.a ∧ s.x ∈ s.b := by
  have a : s.a ∈ H.pencil s.x := by simp [s.pencil]
  have b : s.b ∈ H.pencil s.x := by simp [s.pencil]
  exact ⟨(mem_filter.mp a).2,(mem_filter.mp b).2⟩

/-- A pair met by both quadruples at the same end gives the switch with
the central pair. -/
theorem separate (s : PairEnd H) (fail : MinimalFailure H) (i : Fin 2) :
    ∀ z ∈ s.D i, ¬ (z ∈ s.a ∧ z ∈ s.b) := by
  intro z zd both
  have n := card_erase_add_one zd
  have ds := s.two i
  obtain ⟨w,eq⟩ := card_eq_one.mp (show ((s.D i).erase z).card=1 by omega)
  have rest : w ∈ (s.D i).erase z := eq ▸ mem_singleton_self _
  have zw := (mem_erase.mp rest).1.symm
  have pair : ({z,w} : Finset V) = s.D i := by rw [←eq,insert_erase zd]
  have ed := s.edge i
  have da : s.D i ≠ s.a := fun e => by have h := s.a_size; rw [←e] at h; omega
  have db : s.D i ≠ s.b := fun e => by have h := s.b_size; rw [←e] at h; omega
  have three : ({s.D i,s.a,s.b} : Family V) ⊆ H.pencil z :=
    insert_subset_iff.mpr ⟨mem_filter.mpr ⟨ed,zd⟩,insert_subset_iff.mpr
      ⟨mem_filter.mpr ⟨s.a_mem,both.1⟩,singleton_subset_iff.mpr (mem_filter.mpr ⟨s.b_mem,both.2⟩)⟩⟩
  have zcap := fail.admissible.degree z (H.contained _ ed zd)
  have zp : H.pencil z = {s.D i,s.a,s.b} := (eq_of_subset_of_card_le three
    (by change H.degree z ≤ _; simpa [da,db,s.ab] using zcap)).symm
  have xx := s.x_on
  have on (e : Finset V) (he : e ∈ ({s.a,s.b} : Family V)) : s.x∈e ∧ z∈e := by
    rcases mem_insert.mp he with rfl|he
    · exact ⟨xx.1,both.1⟩
    · exact (mem_singleton.mp he).symm ▸ ⟨xx.2,both.2⟩
  apply switch_impossible fail s.xy zw (pair.symm ▸ (s.away i).symm) s.center (pair.symm ▸ ed)
    s.a_mem s.b_mem s.a_size s.b_size s.ab
  · rw [s.pencil]
    intro e he
    simp only [mem_insert,mem_singleton] at he ⊢
    tauto
  · rw [zp,pair]
    exact subset_insert ..
  · intro e he
    obtain ⟨xe,ze⟩ := on e he
    exact ⟨not_disjoint_iff.mpr ⟨s.x,xe,mem_insert_self ..⟩,
      not_disjoint_iff.mpr ⟨z,ze,mem_insert_self ..⟩⟩
  · intro e he
    obtain ⟨xe,ze⟩ := on e he
    exact ⟨Or.inr ze,Or.inr xe⟩

/-- A labelled pair whose low endpoint only sees the pair and the two
specified quadruples. The other endpoint lies on the opposite quadruple. -/
structure Side (s : PairEnd H) (i : Fin 2) where
  low : V
  high : V
  diff : low≠high
  points : ({low,high} : Finset V) = s.D i
  sparse : H.pencil low ⊆ {s.D i,s.a,s.b}
  orientation : high∈s.a ∧ low∈s.b ∨ high∈s.b ∧ low∈s.a

theorem side (s : PairEnd H) (fail : MinimalFailure H) (i : Fin 2) : Nonempty (Side s i) := by
  let d := s.D i
  let B := boundary H {d}
  have ds : d.card=2 := s.two i
  have dh : d∈H.edges := s.edge i
  have z : B.card=3 := s.boundary_size i
  have member (g : Finset V) (gh : g∈H.edges) (ne : g≠d) (meet : ¬Disjoint d g) : g∈B :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨gh,by simpa using ne⟩,by simpa [support] using
      (show ¬Disjoint g d from fun h => meet h.symm)⟩
  have big (g : Finset V) (size : g.card=4) : g≠d := fun e => by rw [e,ds] at size; omega
  have aB := member s.a s.a_mem (big _ s.a_size) (s.left i)
  have bB := member s.b s.b_mem (big _ s.b_size) (s.right i)
  have bE : s.b∈B.erase s.a := mem_erase.mpr ⟨s.ab.symm,bB⟩
  obtain ⟨f,fb,rest⟩ := partner (show (B.erase s.a).card=2 by rw [card_erase_of_mem aB,z]) bE
  have fE : f∈B.erase s.a := by simp [rest]
  obtain ⟨_,fB⟩ := mem_erase.mp fE
  have eqB : B={s.a,s.b,f} := by rw [←rest,insert_erase aB]
  obtain ⟨outside,_⟩ := mem_filter.mp fB
  obtain ⟨fh,notD⟩ := mem_sdiff.mp outside
  have fd : f≠d := by simpa using notD
  have free : ¬d ⊆ f := fun sub => fd (fail.no_contained_edges dh fh sub).symm
  obtain ⟨l,ld,lf⟩ := not_subset.mp free
  have rem := card_erase_add_one ld
  obtain ⟨h,eq⟩ := card_eq_one.mp (show (d.erase l).card=1 by omega)
  have hm : h∈d.erase l := eq ▸ mem_singleton_self _
  have nh := (mem_erase.mp hm).1.symm
  have pts : ({l,h} : Finset V)=d := by rw [←eq,insert_erase ld]
  have pen : H.pencil l ⊆ {d,s.a,s.b} := by
    intro g hg
    obtain ⟨gh,lg⟩ := mem_filter.mp hg
    by_cases ne : g=d
    · exact mem_insert.mpr (Or.inl ne)
    have mem := member g gh ne (not_disjoint_iff.mpr ⟨l,ld,lg⟩)
    rw [eqB] at mem
    simp only [mem_insert,mem_singleton] at mem ⊢
    rcases mem with a|b|ff
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr b)
    · exact (lf (ff ▸ lg)).elim
  have meets (g : Finset V) (meet : ¬Disjoint d g) : l∈g ∨ h∈g := by
    obtain ⟨v,vd,vg⟩ := not_disjoint_iff.mp meet
    rw [←pts] at vd
    rcases mem_insert.mp vd with rfl|vd
    · exact Or.inl vg
    · exact Or.inr (mem_singleton.mp vd ▸ vg)
  have inA := meets s.a (s.left i)
  have inB := meets s.b (s.right i)
  have ll := s.separate fail i l ld
  have hh := s.separate fail i h (mem_erase.mp hm).2
  exact ⟨⟨l,h,nh,pts,pen,by tauto⟩⟩

end SparseTuran.HY.PairEnd
