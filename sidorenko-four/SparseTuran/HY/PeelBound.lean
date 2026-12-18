import SparseTuran.HY.Peel

namespace SparseTuran.HY
open Finset
variable {V : Type*} [DecidableEq V]

/-- Adding a long edge with a private point to an avoiding core gives the
primitive (uncorrected) bound. Every one-boundary block can be peeled while
preserving avoidance, and a zero-boundary block cannot occur. -/
theorem AvoidingCore.primitive_bound {H P K : Hypergraph V} (m : MinimalFailure H)
    {X c f : Finset V} (core : AvoidingCore H K X c) {b : V}
    (fresh : b∉K.vertices) (bf : b∈f) (long : 3≤f.card)
    (edit : P.edges=insert f K.edges) (ok : Admissible P) (small : size P<size H) :
    24*P.τ ≤ weight P := by
  classical
  by_cases existsBlock : ∃ R : Hypergraph V, Bad R ∧ R.edges ⊆ P.edges ∧ (boundary P R.edges).card≤1
  · obtain ⟨R,bad,inc,low⟩ := existsBlock
    have banned : f∉R.edges := by
      intro rf
      have rb : b∈R.vertices := R.contained _ rf bf
      have sub : R.pencil b ⊆ {f} := by
        intro d hd
        obtain ⟨de,bd⟩ := mem_filter.mp hd
        rcases mem_insert.mp (edit ▸ inc de) with eq|hm
        · exact mem_singleton.mpr eq
        · exact (fresh (K.contained _ hm bd)).elim
      have deg : R.degree b ≤ 1 := by simpa using card_le_card sub
      obtain ⟨d,dr,ds⟩ := bad.leaf_pair rb deg
      have same := mem_singleton.mp (sub dr)
      rw [same] at ds; omega
    have rk : R.edges ⊆ K.edges := by
      intro d hd
      have inP := inc hd
      rw [edit] at inP
      exact (mem_insert.mp inP).resolve_left (fun eq => banned (eq ▸ hd))
    have sub : boundary K R.edges ⊆ boundary P R.edges := by
      intro d hd
      obtain ⟨dm,touch⟩ := mem_filter.mp hd
      obtain ⟨dk,nr⟩ := mem_sdiff.mp dm
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨edit ▸ mem_insert_of_mem dk,nr⟩,touch⟩
    obtain ⟨g,gm⟩ := core.not_closed m bad rk
    have bp : boundary P R.edges = {g} := Eq.symm
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr (sub gm)) (by simpa using low))
    have bk : boundary K R.edges = {g} := Subset.antisymm (bp ▸ sub) (singleton_subset_iff.mpr gm)
    have nf : f ∉ K.edges := fun k => fresh (K.contained _ k bf)
    have dis : Disjoint f R.vertices := by
      apply disjoint_left.mpr
      intro z zf zr
      have touch : ¬ Disjoint f R.vertices := not_disjoint_iff.mpr ⟨z,zf,zr⟩
      have fp : f ∈ boundary P R.edges := mem_filter.mpr ⟨mem_sdiff.mpr
        ⟨edit ▸ mem_insert_self ..,banned⟩,bad.full_support ▸ touch⟩
      have eq := mem_singleton.mp (bp ▸ fp)
      exact nf (eq ▸ (mem_sdiff.mp (mem_filter.mp gm).1).1)
    let P' := P.delete R.vertices
    let K' := K.delete R.vertices
    have next : P'.edges=insert f K'.edges := by
      ext d
      simp only [P',K',Hypergraph.delete,edit,mem_filter,mem_insert]
      by_cases eq : d=f <;> simp_all
    have vsub : R.vertices ⊆ P.vertices := bad.full_support ▸ support_within inc
    have npos := card_pos.mpr bad.vertices_nonempty
    have count := card_sdiff_add_card_eq_card vsub
    have ec := card_le_card (show P'.edges ⊆ P.edges from filter_subset ..)
    have decrease : size P'<size P := by
      change (P.vertices \ R.vertices).card + P'.edges.card < P.vertices.card + P.edges.card
      omega
    have bound := AvoidingCore.primitive_bound m (core.peel m bad rk bk)
      (show b∉K'.vertices from fun h => fresh (mem_sdiff.mp h).1) bf long next
      (delete_admissible ok _) (decrease.trans small)
    have tau : P.τ ≤ R.τ+P'.τ := peel_tau bad bp
    have bill : weight P = weight R+weight P'+edgeWeight g.card := peel_weight bad inc bp
    have pay := bad.exact
    have z : 4 ≤ edgeWeight g.card := by unfold edgeWeight; split_ifs <;> decide
    omega
  · have zero (i : ℕ) (sz : i≤1) : blocks P i = ∅ := by
      apply eq_empty_of_forall_not_mem
      intro F hf
      obtain ⟨inc,⟨R,bad,ed,_⟩,size⟩ := mem_blocks.mp hf
      exact existsBlock ⟨R,bad,ed ▸ inc,by rw [ed,size]; exact sz⟩
    have b0z : b0 P = 0 := by simp [b0,zero 0 (by decide)]
    have b1z : b1 P = 0 := by
      apply Nat.le_zero.mp
      apply Finset.sup_le
      intro N hn
      have sub := (mem_packings.mp hn).1
      simp [zero 1 (by decide)] at sub
      simp [sub]
    have good := m.smaller P ok small
    simpa [Bound,phi,b0z,b1z] using good
termination_by size P

end SparseTuran.HY
