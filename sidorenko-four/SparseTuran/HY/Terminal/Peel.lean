import SparseTuran.HY.Terminal.Reduction

namespace SparseTuran.HY.Terminal

open Finset

variable {V : Type*} [DecidableEq V] {K : Hypergraph V}

def pairs (H : Hypergraph V) := H.edges.filter fun e => e.card = 2

/-- Peeling a two-edge with one outside edge gains at least 26 in uncorrected
weight: remove both endpoints, the pair, and its only outside edge. -/
theorem peel_one (ok : Admissible K) (lin : Linear K) {d : Finset V}
    (hd : d ∈ K.edges) (ds : d.card = 2) (bd : (boundary K {d}).card = 1)
    (few : (pairs K).card ≤ 2) : ∃ L : Hypergraph V, Admissible L ∧ size L < size K ∧
      K.τ ≤ L.τ + 1 ∧ weight L + 26 ≤ weight K ∧ 2*b0 L + b1 L ≤ 2 := by
  classical
  obtain ⟨f,eq⟩ := card_eq_one.mp bd
  have fm : f ∈ boundary K {d} := by simp [eq]
  obtain ⟨out,meets⟩ := mem_filter.mp fm
  obtain ⟨fh,ne'⟩ := mem_sdiff.mp out
  have ne : f ≠ d := by simpa using ne'
  have supportD : support ({d} : Family V) = d := by simp [support]
  rw [supportD] at meets
  obtain ⟨v,vf,vd⟩ := not_disjoint_iff.mp meets
  have rest : (d.erase v).card = 1 := by rw [card_erase_of_mem vd,ds]
  obtain ⟨w,weq⟩ := card_eq_one.mp rest
  have west : w ∈ d.erase v := by simp [weq]
  obtain ⟨wv,wd⟩ := mem_erase.mp west
  have wf : w ∉ f := fun h => ne (unique_edge lin fh hd wv h wd vf vd)
  have dset : ({v} : Finset V) ∪ {w} = d := by rw [← insert_eq,←weq,insert_erase vd]
  have unchanged (g : Finset V) (hg : g ∈ (K.delete {v}).edges) : g \ {w} = g := by
    obtain ⟨gh,no⟩ := mem_filter.mp hg
    have gv : v ∉ g := disjoint_singleton_right.mp no
    have gd : g ≠ d := fun h => gv (h.symm ▸ vd)
    have gw : w ∉ g := by
      intro gx
      have gb : g ∈ boundary K {d} := mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨gh,by simpa using gd⟩,supportD.symm ▸ not_disjoint_iff.mpr ⟨w,gx,wd⟩⟩
      rw [eq,mem_singleton] at gb
      exact wf (gb ▸ gx)
    exact sdiff_eq_self_iff_disjoint.mpr (disjoint_singleton_right.mpr gw)
  let r : Room K {v} {w} := fun g hg =>
    (unchanged g hg).symm ▸ (ok.edge_size g (mem_filter.mp hg).1).1
  let L := reduced K {v} {w} r
  have stats := reduction_stats ok lin {v} {w} (dset.symm ▸ K.contained d hd)
    (dset.symm ▸ K.nonempty d hd) r
  obtain ⟨adm,smaller,lift,weightBound⟩ := stats
  have cost : (∑ g ∈ (K.delete {v}).edges, damage {w} g) = 0 :=
    sum_eq_zero (fun g hg => by simp [damage,unchanged g hg])
  have sub : ({d,f} : Family V) ⊆ lost K {v} := by
    rw [lost_single]
    exact insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hd,vd⟩,singleton_subset_iff.mpr (mem_filter.mpr ⟨fh,vf⟩)⟩
  have edgeGain := sum_le_sum_of_subset_of_nonneg sub
    (f := fun e : Finset V => edgeWeight e.card) (fun _ _ _ => Nat.zero_le _)
  have bounds := ok.edge_size f fh
  have fw : 4 ≤ edgeWeight f.card := by unfold edgeWeight; split_ifs <;> omega
  change edgeSum {d,f} ≤ edgeSum (lost K {v}) at edgeGain
  have calcW : edgeSum {d,f} = 10 + edgeWeight f.card := by simp [edgeSum,ne.symm,ds,edgeWeight]
  rw [calcW] at edgeGain
  rw [cost,dset,ds] at weightBound
  change weight L + _ + _ ≤ _ at weightBound
  refine ⟨L,adm,smaller,by simpa using lift,by omega,?_⟩
  have twoSub : pairs L ⊆ (pairs K).erase d := by
    intro g hg
    obtain ⟨mem,gs⟩ := mem_filter.mp hg
    obtain ⟨b,hb,rfl⟩ := mem_image.mp mem
    rw [unchanged b hb] at gs ⊢
    have vno := disjoint_singleton_right.mp (mem_filter.mp hb).2
    exact mem_erase.mpr ⟨fun eq => vno (eq.symm ▸ vd),mem_filter.mpr ⟨(mem_filter.mp hb).1,gs⟩⟩
  have cnt := card_le_card twoSub
  have er := card_erase_add_one (mem_filter.mpr ⟨hd,ds⟩ : d ∈ pairs K)
  change ((pairs K).erase d).card + 1 = (pairs K).card at er
  have bound := correction_at_most (H := L) (pairs L) (by
    intro F hF
    obtain ⟨g,gh,gs,rfl⟩ := embedded_linear (linear_reduce lin {v} {w} r.can) hF
    exact ⟨g,mem_inter.mpr ⟨mem_singleton_self _,mem_filter.mpr ⟨gh,gs⟩⟩⟩)
  omega

end SparseTuran.HY.Terminal
