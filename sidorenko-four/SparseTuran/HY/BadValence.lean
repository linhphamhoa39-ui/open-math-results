import SparseTuran.HY.PencilPairs
import SparseTuran.HY.TwoLeaf

namespace SparseTuran.HY
open Finset
variable {V : Type*} [DecidableEq V]

/-- At each point the bad graph has a two-edge, a triple and another edge, or
at least three incident edges. -/
def LocalValence (H : Hypergraph V) (v : V) : Prop :=
  (∃ d∈H.pencil v, d.card=2) ∨
  ∃ a∈H.pencil v, ∃ b∈H.pencil v, a≠b ∧ (a.card=3 ∨ ∃ c∈H.pencil v, c≠a ∧ c≠b)

private theorem LocalValence.mono {H K : Hypergraph V} {z : V} (h : LocalValence H z)
    (keep : H.pencil z ⊆ K.pencil z) : LocalValence K z := by
  rcases h with ⟨d,hd,s⟩|⟨a,ha,b,hb,n,v⟩
  · exact Or.inl ⟨d,keep hd,s⟩
  · refine Or.inr ⟨a,keep ha,b,keep hb,n,?_⟩
    rcases v with c|⟨d,hd,da,db⟩
    · exact Or.inl c
    · exact Or.inr ⟨d,keep hd,da,db⟩

private theorem join_local {P Q H : Hypergraph V} {e f : Finset V} {x z : V}
    (op : Join P Q H e f x) (old : LocalValence P z) : LocalValence H z := by
  by_cases ze : z∈e
  · have nx : x∉e∪f := fun h => op.fresh ((union_subset_union (P.contained _ op.left_mem)
        (Q.contained _ op.right_mem)) h)
    have ne : insert x e ≠ e∪f := fun eq => nx (eq ▸ mem_insert_self ..)
    have xe : x∉e := fun h => nx (mem_union_left _ h)
    exact Or.inr ⟨insert x e,mem_filter.mpr ⟨by simp [op.edges],mem_insert_of_mem ze⟩,
      e∪f,mem_filter.mpr ⟨by simp [op.edges],mem_union_left _ ze⟩,ne,
      Or.inl (by simp [xe,op.left_size])⟩
  · apply old.mono
    intro d hd
    obtain ⟨hm,zd⟩ := mem_filter.mp hd
    have de : d≠e := fun eq => ze (eq ▸ zd)
    exact mem_filter.mpr ⟨by simp [op.edges,hm,de],zd⟩

theorem Bad.local_valence {H : Hypergraph V} (bad : Bad H) : ∀ v∈H.vertices, LocalValence H v := by
  induction bad with
  | atom ha =>
    obtain ⟨e,sz,vs,es⟩ := ha
    intro z hz
    exact Or.inl ⟨e,mem_filter.mpr ⟨es ▸ mem_singleton_self _,vs ▸ hz⟩,sz⟩
  | @fork P H e x y _ op ih =>
    intro z hz
    rw [op.vertices] at hz
    simp only [mem_insert] at hz
    by_cases fresh : z=x ∨ z=y
    · exact Or.inl ⟨{x,y},mem_filter.mpr ⟨by simp [op.edges],by simpa using fresh⟩,by simp [op.distinct]⟩
    have old := ih z (by tauto)
    have nx : x∉e := fun h => op.left_new (P.contained _ op.member h)
    have ny : y∉e := fun h => op.right_new (P.contained _ op.member h)
    by_cases ze : z∈e
    · have a : insert x e ∈ H.pencil z := mem_filter.mpr ⟨by simp [op.edges],mem_insert_of_mem ze⟩
      have b : insert y e ∈ H.pencil z := mem_filter.mpr ⟨by simp [op.edges],mem_insert_of_mem ze⟩
      have ne : insert x e ≠ insert y e := fun eq =>
        (show x ∉ insert y e by simp [op.distinct,nx]) (eq ▸ mem_insert_self ..)
      rcases op.size with two|three
      · exact Or.inr ⟨_,a,_,b,ne,Or.inl (by simp [nx,two])⟩
      · have keep (d : Finset V) (hd : d∈P.pencil z) (de : d≠e) :
            d∈H.pencil z ∧ d≠insert x e ∧ d≠insert y e := by
          obtain ⟨dm,zd⟩ := mem_filter.mp hd
          exact ⟨mem_filter.mpr ⟨by simp [op.edges,dm,de],zd⟩,
            fun eq => op.left_new (P.contained _ dm (eq ▸ mem_insert_self ..)),
            fun eq => op.right_new (P.contained _ dm (eq ▸ mem_insert_self ..))⟩
        rcases old with ⟨d,hd,dz⟩|⟨d,hd,f,hf,nd,_⟩
        · exact Or.inl ⟨d,(keep d hd (fun h => by rw [h,three] at dz; omega)).1,dz⟩
        · have other : ∃ c∈P.pencil z, c≠e := by
            by_cases dm : d=e
            · exact ⟨f,hf,dm ▸ nd.symm⟩
            · exact ⟨d,hd,dm⟩
          obtain ⟨c,hc,ce⟩ := other
          obtain ⟨cm,ca,cb⟩ := keep c hc ce
          exact Or.inr ⟨_,a,_,b,ne,Or.inr ⟨c,cm,ca,cb⟩⟩
    · apply old.mono
      intro d hd
      obtain ⟨dh,zd⟩ := mem_filter.mp hd
      have de : d≠e := fun eq => ze (eq ▸ zd)
      exact mem_filter.mpr ⟨by simp [op.edges,dh,de],zd⟩
  | @join P Q H e f x _ _ op ip iq =>
    intro v hv
    rw [op.vertices] at hv
    simp only [mem_insert,mem_union] at hv
    rcases hv with rfl|vp|vq
    · have fresh := op.fresh
      have nv : v∉e := fun h => fresh (mem_union_left _ (P.contained _ op.left_mem h))
      have nf : v∉f := fun h => fresh (mem_union_right _ (Q.contained _ op.right_mem h))
      have sep := op.apart.mono (P.contained _ op.left_mem) (Q.contained _ op.right_mem)
      have ne : insert v e ≠ insert v f := by
        intro eq
        have same := congrArg (fun g : Finset V => g.erase v) eq
        simp [nv,nf] at same
        have empty := disjoint_self.mp (same ▸ sep : Disjoint f f)
        have sz := op.right_size; simp [empty] at sz
      exact Or.inr ⟨insert v e,mem_filter.mpr ⟨by simp [op.edges],mem_insert_self ..⟩,
        insert v f,mem_filter.mpr ⟨by simp [op.edges],mem_insert_self ..⟩,ne,Or.inl (by simp [nv,op.left_size])⟩
    · exact join_local op (ip v vp)
    · exact join_local op.opposite (iq v vq)

theorem Bad.leaf_pair {R : Hypergraph V} (bad : Bad R) {x : V} (xR : x ∈ R.vertices)
    (leaf : R.degree x ≤ 1) : ∃ d∈R.pencil x, d.card=2 := by
  rcases bad.local_valence x xR with pair|⟨a,ha,b,hb,ab,_⟩
  · exact pair
  · exact (ab (card_le_one.mp leaf a ha b hb)).elim

/-- Henning–Yeo Claim 6. No outside two-edge touches an embedded bad graph. -/
theorem MinimalFailure.pair_avoids_bad {H R : Hypergraph V} (m : MinimalFailure H)
    (bad : Bad R) (inside : R.edges ⊆ H.edges) {e : Finset V} (he : e∈H.edges) (sz : e.card=2)
    (out : e∉R.edges) : Disjoint e R.vertices := by
  by_contra touch
  obtain ⟨x,xe,xr⟩ := not_disjoint_iff.mp touch
  have pen : e∈H.pencil x := mem_filter.mpr ⟨he,xe⟩
  have ss : R.pencil x ⊆ H.pencil x := filter_subset_filter _ inside
  have cap := m.admissible.degree _ (H.contained _ he xe)
  have np : e∉R.pencil x := fun hm => out (mem_filter.mp hm).1
  rcases bad.local_valence x xr with ⟨d,dm,ds⟩|⟨a,ha,b,hb,ab,choice⟩
  · exact disjoint_left.mp (m.pairs_disjoint he (inside (mem_filter.mp dm).1) sz ds
      (fun eq => np (eq ▸ dm))) xe (mem_filter.mp dm).2
  · have trio := insert_subset pen (insert_subset (ss ha) (singleton_subset_iff.mpr (ss hb)))
    have ea : e≠a := fun eq => np (eq ▸ ha)
    have eb : e≠b := fun eq => np (eq ▸ hb)
    have ct : ({e,a,b} : Family V).card = 3 := by simp [ea,eb,ab]
    have low := card_le_card trio
    change (H.pencil x).card ≤ 3 at cap
    have deg : H.degree x=3 := by change (H.pencil x).card=3; omega
    rcases choice with three|⟨c,hc,ca,cb⟩
    · have four := m.pair_cubic he (inside (mem_filter.mp ha).1) sz ea xe (mem_filter.mp ha).2 deg
      omega
    · have sole : {e,a,b} = H.pencil x := eq_of_subset_of_card_le trio (by omega)
      have mem : c∈({e,a,b} : Family V) := sole ▸ ss hc
      have ce : c≠e := fun eq => np (eq ▸ hc)
      simp [ce,ca,cb] at mem

end SparseTuran.HY
