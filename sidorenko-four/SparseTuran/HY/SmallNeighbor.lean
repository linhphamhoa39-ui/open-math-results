import SparseTuran.HY.NeighborPatch
import SparseTuran.HY.OneNeighbor

namespace SparseTuran.HY
open Finset Terminal
variable {V : Type*} [DecidableEq V]

namespace PairFrame
variable {H R : Hypergraph V} {s t : V} {e f u : Finset V} (h : PairFrame H s t e f)
include h

/-- When the two old outer edges have the same outside points, every bad block
using the replacement expands by one of the defining fork operations. -/
theorem fork_boundary (m : MinimalFailure H) (sub : u ⊆ (e ∪ f) \ {s,t}) (pos : u.Nonempty)
    (sz : u.card = 2 ∨ u.card = 3) (left : e = insert s u) (right : f = insert t u)
    (bad : Bad R) (inside : R.edges ⊆ (h.patch sub pos).graph.edges) (mem : u ∈ R.edges) :
    2 ≤ (boundary (h.patch sub pos).graph R.edges).card := by
  let K := (h.patch sub pos).graph
  have rv : R.vertices ⊆ H.vertices \ {s,t} := bad.full_support ▸ support_within inside
  have avoidS : s ∉ R.vertices := fun z => (mem_sdiff.mp (rv z)).2 (by simp)
  have avoidT : t ∉ R.vertices := fun z => (mem_sdiff.mp (rv z)).2 (by simp)
  let E := insert {s,t} (insert e (insert f (R.edges.erase u)))
  have old : E ⊆ H.edges := by
    apply insert_subset h.main (insert_subset h.left_mem (insert_subset h.right_mem ?_))
    intro d hd
    have ed := inside (mem_of_mem_erase hd)
    rw [h.patch_edges] at ed
    exact (mem_filter.mp ((mem_insert.mp ed).resolve_left (mem_erase.mp hd).1)).1
  let G : Hypergraph V := ⟨insert s (insert t R.vertices),E,by
    intro d hd z zd
    simp only [E,mem_insert,mem_erase] at hd
    rcases hd with rfl|rfl|rfl|⟨_,r⟩
    · rcases mem_insert.mp zd with a|b
      · simp [a]
      · simp [mem_singleton.mp b]
    · rw [left] at zd
      exact (mem_insert.mp zd).elim (fun eq => eq ▸ mem_insert_self ..)
        (fun k => mem_insert_of_mem (mem_insert_of_mem (R.contained _ mem k)))
    · rw [right] at zd
      exact (mem_insert.mp zd).elim (fun eq => eq ▸ mem_insert_of_mem (mem_insert_self ..))
        (fun k => mem_insert_of_mem (mem_insert_of_mem (R.contained _ mem k)))
    · exact mem_insert_of_mem (mem_insert_of_mem (R.contained _ r zd)),
    fun d hd => H.nonempty d (old hd)⟩
  have op : Fork R G u s t := ⟨mem,sz,avoidS,avoidT,h.distinct,rfl,by
    change E = _; simp only [E,left,right]⟩
  have good := Bad.fork bad op
  apply le_trans (m.two_boundary good old)
  apply card_le_card
  intro d hd
  obtain ⟨dm,touch⟩ := mem_filter.mp hd
  obtain ⟨dh,ng⟩ := mem_sdiff.mp dm
  change d ∉ E at ng
  simp only [E,mem_insert,mem_erase,not_or] at ng
  have dis := h.outside dh ng.1 ng.2.1 ng.2.2.1
  obtain ⟨z,zd,zg⟩ := not_disjoint_iff.mp touch
  have zv : z ∈ G.vertices := good.full_support ▸ zg
  change z ∈ insert s (insert t R.vertices) at zv
  have zz : z ∉ ({s,t} : Finset V) := disjoint_left.mp dis zd
  have zr : z ∈ R.vertices := by simp only [mem_insert,mem_singleton,not_or] at zz zv; tauto
  have du : d ≠ u := fun eq => h.no_edge_within m dh (eq ▸ sub)
  have nr : d ∉ R.edges := fun k => ng.2.2.2 ⟨du,k⟩
  have dk : d ∈ K.edges := h.patch_edges sub pos ▸ mem_insert_of_mem (mem_filter.mpr ⟨dh,dis⟩)
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨dk,nr⟩,not_disjoint_iff.mpr ⟨z,zd,bad.full_support ▸ zr⟩⟩

theorem small_impossible (m : MinimalFailure H) (small : ((e ∪ f) \ {s,t}).card ≤ 4) : False := by
  let X := (e ∪ f) \ {s,t}
  have lo : 2 ≤ X.card := h.two_neighbors m
  have pos : X.Nonempty := card_pos.mp (by omega)
  have hh := h.patch_cost (u:=X) Subset.rfl pos m ⟨lo,small⟩
  have ub := h.patch_covered (u:=X) Subset.rfl pos m (fun _ hx _ => hx)
  let K := (h.patch (u:=X) Subset.rfl pos).graph
  change 22 + edgeWeight e.card + edgeWeight f.card < 24 + edgeWeight X.card + (2*b0 K+b1 K) at hh
  change 2*b0 K+b1 K ≤ 2 at ub
  have boundE : e ⊆ insert s X := by
    intro z ze
    by_cases zp : z ∈ ({s,t} : Finset V)
    · exact mem_insert.mpr (Or.inl (mem_singleton.mp (h.left ▸ mem_inter.mpr ⟨ze,zp⟩)))
    · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_union_left _ ze,zp⟩)
  have boundF : f ⊆ insert t X := by
    intro z zf
    by_cases zp : z ∈ ({s,t} : Finset V)
    · exact mem_insert.mpr (Or.inl (mem_singleton.mp (h.right ▸ mem_inter.mpr ⟨zf,zp⟩)))
    · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_union_right _ zf,zp⟩)
  have capE := (card_le_card boundE).trans (card_insert_le ..)
  have capF := (card_le_card boundF).trans (card_insert_le ..)
  have eW := m.admissible.edge_size _ h.left_mem
  have fW := m.admissible.edge_size _ h.right_mem
  change X.card ≤ 4 at small
  have shape : (X.card = 2 ∨ X.card = 3) ∧ e.card = X.card+1 ∧ f.card = X.card+1 := by
    unfold edgeWeight at hh
    split_ifs at hh <;> omega
  have left : e = insert s X := eq_of_subset_of_card_le boundE ((card_insert_le ..).trans_eq shape.2.1.symm)
  have right : f = insert t X := eq_of_subset_of_card_le boundF ((card_insert_le ..).trans_eq shape.2.2.symm)
  have zero (i : ℕ) (ci : i ≤ 1) : blocks K i = ∅ := by
    apply eq_empty_of_forall_not_mem
    intro F hf
    obtain ⟨bs,⟨R,bad,rfl,_⟩,c⟩ := mem_blocks.mp hf
    by_cases mem : X ∈ R.edges
    · have bound : 2 ≤ (boundary K R.edges).card :=
        h.fork_boundary m Subset.rfl pos shape.1 left right bad bs mem
      omega
    · obtain ⟨_,x,hx,_,_⟩ := h.patch_avoider (u:=X) Subset.rfl pos m bad bs mem (c ▸ ci)
      exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hx).1
  have bz : b1 K = 0 := by
    apply Nat.le_zero.mp
    apply Finset.sup_le
    intro M hm
    have ss := (mem_packings.mp hm).1
    simp [zero 1 (by decide)] at ss
    simp [ss]
  rw [bz,show b0 K = 0 by simp [b0,zero 0 (by decide)],shape.2.1,shape.2.2] at hh
  rcases shape.1 with c|c <;> simp [c,edgeWeight] at hh

end PairFrame
end SparseTuran.HY
