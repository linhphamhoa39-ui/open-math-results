import SparseTuran.HY.Terminal.Finish
import SparseTuran.HY.Terminal.Tripod
import SparseTuran.HY.Middle.Leaf

namespace SparseTuran.HY.Terminal

open Finset

variable {V : Type*} [DecidableEq V] {H : Hypergraph V}

/-- Claim 15, stated on the actual pencil of each degree-two vertex. -/
def TwoTriples (H : Hypergraph V) :=
  ∀ v ∈ H.vertices, H.degree v = 2 → ∀ e ∈ H.pencil v, e.card = 3

theorem TwoTriples.counts (only : TwoTriples H) (sz : LegalSizes H) {v : V}
    (hv : v ∈ H.vertices) (two : H.degree v = 2) :
    (triples H v).card = 2 ∧ (quads H v).card = 0 := by
  have eq : triples H v = H.pencil v := filter_eq_self.mpr (only v hv two)
  have count := degree_counts sz v
  change (H.pencil v).card = 2 at two
  rw [eq] at count ⊢
  change (H.pencil v).card = _ at count
  omega

theorem tris_at_most (failure : MinimalFailure H) (sz : LegalSizes H)
    (mixed : Mixed H) (v : V) (hv : v ∈ H.vertices) : (triples H v).card ≤ 2 := by
  have deg := failure.admissible.degree v hv
  have eq := degree_counts sz v
  by_cases d : H.degree v = 3
  · have := card_pos.mpr (mixed v hv d).2
    omega
  · omega

def Fan.permute (f : Fan H) (σ : Equiv.Perm (Fin 3)) : Fan H :=
  let eq : univ.map (σ.toEmbedding.trans f.point) = univ.map f.point := by
    ext x
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact mem_map.mpr ⟨σ i,mem_univ _,rfl⟩
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact mem_map.mpr ⟨σ.symm i,mem_univ _,by simp⟩
  { point := σ.toEmbedding.trans f.point
    arm := fun i => f.arm (σ i)
    middle := eq.symm ▸ f.middle
    armTriple := fun i => f.armTriple (σ i)
    other := fun i h => f.other (σ i) (h.trans eq) }

/-- Henning–Yeo Claim 17. Every triple has a vertex of degree three. -/
theorem claim17 (failure : MinimalFailure H) (lin : Linear H) (sz : LegalSizes H)
    (only : TwoTriples H) {e : Finset V} (he : e ∈ H.edges) (three : e.card = 3) :
    ∃ v ∈ e, H.degree v = 3 := by
  classical
  by_contra! no
  have two (v : V) (hv : v ∈ e) : H.degree v = 2 := by
    have vertex := H.contained e he hv
    have l := failure.minimum_degree v vertex
    have u := failure.admissible.degree v vertex
    have := no v hv
    omega
  obtain ⟨f,center⟩ := fan_of_triple e he three (fun v hv =>
    (only.counts sz (H.contained e he hv) (two v hv)).1)
  have deg (i : Fin 3) := two (f.point i) (center ▸ f.in_middle i)
  let mixed := claim16 failure lin sz
  by_cases meet : ∀ i j, i ≠ j → (f.arm i ∩ f.arm j).Nonempty
  · obtain ⟨g,edges,_,g1,g2⟩ := f.tetra_of_mutual lin (tris_at_most failure sz mixed) meet
    apply forbid_tetra failure lin sz mixed g edges
    right
    have q (i : Fin 3) := (only.counts sz (H.contained _ f.middle (f.in_middle i)) (deg i)).2
    simp [g1,g2,q]
  · push_neg at meet
    obtain ⟨i,j,diff,apart⟩ := meet
    let a := Equiv.swap 0 i
    let b := Equiv.swap 1 (a.symm j)
    let σ := b.trans a
    have a0 : a 0 = i := Equiv.swap_apply_left _ _
    have a1 : a.symm j ≠ 0 := by
      intro eq
      have h := congrArg a eq
      simp [a0] at h
      exact diff h.symm
    have s0 : σ 0 = i := by simp [σ,b,Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 3) ≠ 1) a1.symm,a0]
    have s1 : σ 1 = j := by simp [σ,b]
    apply (f.permute σ).disjoint_disposition failure lin sz (fun k => deg (σ k))
    change Disjoint (f.arm (σ 0)) (f.arm (σ 1))
    rw [s0,s1,disjoint_iff_inter_eq_empty]
    exact not_nonempty_iff_eq_empty.mp apart

end SparseTuran.HY.Terminal
