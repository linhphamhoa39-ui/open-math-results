import SparseTuran.HY.Middle.BadDegree

namespace SparseTuran.HY
open Finset
variable {V : Type*} [DecidableEq V]

theorem positive_block {K : Hypergraph V} (pos : 0 < 2*b0 K+b1 K) :
    ∃ F : Family V, Embedded K F ∧ (boundary K F).card ≤ 1 := by
  classical
  by_contra! no
  have bound : weightedCorrection K ≤ 0 := by
    apply Finset.sup_le
    intro M hm
    have eq : (∑ F ∈ M, credit K F) = 0 := sum_eq_zero fun F hf => by
      have high := no F (mem_candidates.mp ((mem_collections.mp hm).1 hf))
      unfold credit
      omega
    exact eq.le
  rw [correction_eq_weighted] at bound
  omega

theorem correction_zero_of {K : Hypergraph V}
    (two : ∀ F, Embedded K F → 2 ≤ (boundary K F).card) : 2*b0 K+b1 K=0 := by
  by_contra! pos
  obtain ⟨F,emb,low⟩ := positive_block (Nat.pos_of_ne_zero pos)
  have := two F emb
  omega

/-- A positive block following a two-to-one replacement has to contain the
replacement edge. -/
theorem replacement_used {H K : Hypergraph V} {a b f : Finset V}
    (edit : K.edges = insert f ((H.edges.erase a).erase b)) (four : FourBoundary H)
    {F : Family V} (emb : Embedded K F) (low : (boundary K F).card ≤ 1) : f ∈ F := by
  by_contra nf
  have sub : F ⊆ H.edges := by
    intro e he
    have mem := emb.1 he
    rw [edit] at mem
    exact mem_of_mem_erase (mem_of_mem_erase ((mem_insert.mp mem).resolve_left (fun h => nf (h ▸ he))))
  have high := four F ⟨sub,emb.2⟩
  have dec := boundary_two_removed (a:=a) (b:=b) (H:=H) (K:=K) (by rw [edit]; exact subset_insert ..) F
  omega

private theorem inserts_overlap {x y : V} {t : Finset V} (ne : x ≠ y) :
    (insert x t ∩ insert y t)=t := by
  ext z
  simp only [mem_inter,mem_insert]
  constructor
  · rintro ⟨rfl|h,hh⟩
    · exact hh.resolve_left ne
    · exact h
  · exact fun h => ⟨Or.inr h,Or.inr h⟩

/-- Every bad graph containing a two-edge is an atom if all its longer
edges come from a family with neither kind of near-equal pair. -/
theorem atom_of_no_long_overlap {H B : Hypergraph V} (failure : MinimalFailure H) (four : FourBoundary H)
    (long : ∀ g ∈ B.edges, 3 ≤ g.card → g ∈ H.edges) (bad : Bad B)
    {d : Finset V} (hd : d ∈ B.edges) (size : d.card = 2) : Atom B := by
  rcases bad.pair_origin hd size with atom|⟨g,hg,f,hf,sg,sf,is⟩|⟨x,y,t,eq,ne,st,xt,yt,eg,ef⟩
  · exact atom
  · have diff : g ≠ f := by intro eq; rw [eq,inter_self,sf] at is; omega
    exact (failure.no_near_equal four (long _ hg (by omega)) (long _ hf (by omega)) diff
      (sg.trans sf.symm) (by omega) (by omega)).elim
  · have a : (insert x t).card=3 := by simp [xt,st]
    have b : (insert y t).card=3 := by simp [yt,st]
    have diff : insert x t ≠ insert y t := by
      intro eq
      have mem : x ∈ insert y t := eq ▸ mem_insert_self ..
      simp [ne,xt] at mem
    exact (failure.no_near_equal four (long _ eg (by omega)) (long _ ef (by omega)) diff
      (a.trans b.symm) (by omega) (by rw [inserts_overlap ne,st,a])).elim

end SparseTuran.HY
