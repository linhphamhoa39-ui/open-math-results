import SparseTuran.HY.Middle.OverlapFrame
import SparseTuran.HY.Middle.Retained

namespace SparseTuran.HY
open Finset Hypergraph
variable {V : Type*} [DecidableEq V] {H : Hypergraph V}

theorem OverlapFrame.third_edge (k : OverlapFrame H) (h : MinimalFailure H) (fb : FourBoundary H) :
    insert k.tip k.tail ∈ H.edges := by
  obtain ⟨u,v,uv,common⟩ := card_eq_two.mp k.pair_two
  have uC : u ∈ k.pair := common ▸ mem_insert_self ..
  have vC : v ∈ k.pair := common ▸ (by simp : v ∈ ({u,v} : Finset V))
  have ut := disjoint_left.mp k.apart uC
  have vt := disjoint_left.mp k.apart vC
  have tipC : k.tip ∉ k.pair := fun m => k.fresh (mem_union_left _ m)
  have tipT : k.tip ∉ k.tail := fun m => k.fresh (mem_union_right _ m)
  have zu : k.tip ≠ u := fun e => tipC (e ▸ uC)
  have zv : k.tip ≠ v := fun e => tipC (e ▸ vC)
  let a := insert k.tip k.pair
  let b := k.pair ∪ k.tail
  let p : Finset V := {v,k.tip}
  let t := insert v k.tail
  let K := H.shrink u (admissibleRoom h.admissible)
  have sa : a.card=3 := k.sizes.1
  have sb : b.card=4 := k.sizes.2
  have sp : p.card=2 := by simp [p,zv.symm]
  have st : t.card=3 := by simp [t,vt,k.tail_two]
  have tp : t≠p := fun eq => by rw [eq,sp] at st; omega
  have pu : H.pencil u={a,b} := k.central_pencil h fb uC
  have pv : H.pencil v={a,b} := k.central_pencil h fb vC
  have ab : a ≠ b := fun eq => by rw [eq,sb] at sa; omega
  have shortA : a.erase u=p := by ext w; simp [a,p,common]; aesop
  have shortB : b.erase u=t := by ext w; simp [b,t,common]; aesop
  have edit : K.edges=insert p (insert t ((H.edges.erase a).erase b)) := by
    rw [show K.edges=_ from shrink_pair_edges (admissibleRoom h.admissible) pu,shortA,shortB]
  have star : K.pencil v={p,t} := by
    rw [show K.pencil v = _ from pencil_of_shrink H u (admissibleRoom h.admissible) uv.symm,pv]
    simp [shortA,shortB]
  have vp : v ∈ p := mem_insert_self ..
  have vt' : v ∈ t := mem_insert_self ..
  have zp : k.tip ∈ p := by simp [p]
  have zt : k.tip ∉ t := by simp [t,zv,tipT]
  have eP : p ∈ K.edges := edit ▸ mem_insert_self ..
  have eT : t ∈ K.edges := edit ▸ mem_insert_of_mem (mem_insert_self ..)
  have bill := h.shrink_pair_cost ab pu (by omega) (by omega)
  change 6+edgeWeight a.card+edgeWeight b.card <
    edgeWeight (a.erase u).card+edgeWeight (b.erase u).card+(2*b0 K+b1 K) at bill
  simp [sa,sb,shortA,shortB,sp,st,edgeWeight] at bill
  obtain ⟨F,emb,low⟩ := positive_block (K:=K) (by omega)
  have use := one_replacement_used edit fb emb low
  obtain ⟨sub,B,bad,edges,vertices⟩ := emb
  have subB : B.edges ⊆ K.edges := edges ▸ sub
  have incident : v ∈ B.vertices := by
    rcases use with hp|ht
    · exact B.contained _ (edges ▸ hp) vp
    · exact B.contained _ (edges ▸ ht) vt'
  have notAtom : ¬ Atom B := by
    rintro ⟨d,sd,_,only⟩
    have eq : p=d := by
      rcases use with hp|ht
      · exact mem_singleton.mp (only ▸ (edges ▸ hp : p ∈ B.edges))
      · have td : t=d := mem_singleton.mp (only ▸ (edges ▸ ht : t ∈ B.edges))
        rw [td,sd] at st
        omega
    have Fone : F={p} := edges.symm.trans (only.trans (congrArg singleton eq.symm))
    have zK := K.contained _ eP zp
    obtain ⟨g,hg,gp,zg⟩ := partner_at (h.shrink_min_degree u zK) eP zp
    have gt : g≠t := fun ht => zt (ht ▸ zg)
    have extra (e) (he : e ∈ K.edges) (ep : e≠p) {y : V} (ye : y ∈ e) (yp : y ∈ p) :
        e ∈ boundary K F := mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,by simpa [Fone] using ep⟩,
          not_disjoint_iff.mpr ⟨y,ye,by simpa [Fone,support] using yp⟩⟩
    have pair : ({g,t} : Family V) ⊆ boundary K F :=
      insert_subset (extra g hg gp zg zp) (singleton_subset_iff.mpr (extra t eT tp vt' vp))
    have ub := card_le_card pair
    simp [gt] at ub
    omega
  have pB : p ∈ B.edges := by
    by_contra absent
    obtain ⟨j,hj,l,hl,jl,vj,vl⟩ := (bad.atom_or_two_at incident).resolve_left notAtom
    have other (e : Finset V) (he : e ∈ B.edges) (ev : v ∈ e) : e=t := by
      have pev : e ∈ K.pencil v := mem_filter.mpr ⟨subB he,ev⟩
      rw [star] at pev
      exact mem_singleton.mp ((mem_insert.mp pev).resolve_left (fun eq => absent (eq ▸ he)))
    exact jl ((other j hj vj).trans (other l hl vl).symm)
  have noBig : ¬OverlapFour B.edges := by
    rintro ⟨j,hj,l,hl,sj,sl,ov⟩
    have original (e) (he : e ∈ B.edges) (se : e.card=4) : e ∈ H.edges := by
      have ek := subB he
      rw [edit] at ek
      rcases mem_insert.mp ek with eq|ek
      · rw [eq,sp] at se; omega
      rcases mem_insert.mp ek with eq|ek
      · rw [eq,st] at se; omega
      exact mem_of_mem_erase (mem_of_mem_erase ek)
    have ne : j≠l := by intro eq; rw [eq,inter_self,sl] at ov; omega
    exact h.no_near_equal fb (original _ hj sj) (original _ hl sl) ne (sj.trans sl.symm) (by omega) (by omega)
  have origin := ((bad.pair_origin pB sp).resolve_left notAtom).resolve_left noBig
  obtain ⟨d,sd,vd,zd,first,second⟩ := PairOrigin.named zv.symm origin
  have eq : insert v d = t := by
    have mem : insert v d ∈ K.pencil v := mem_filter.mpr ⟨subB first,mem_insert_self ..⟩
    rw [star] at mem
    have size : (insert v d).card=3 := by simp [vd,sd]
    exact mem_singleton.mp ((mem_insert.mp mem).resolve_left (fun eq => by rw [eq,sp] at size; omega))
  have tail : d=k.tail := by simpa [t,vd,vt] using congrArg (fun e : Finset V => e.erase v) eq
  rw [tail] at second
  have restored := subB second
  rw [edit] at restored
  rcases mem_insert.mp restored with wrong|restored
  · have card := congrArg Finset.card wrong
    simp [tipT,k.tail_two,sp] at card
  rcases mem_insert.mp restored with wrong|restored
  · exact (zt (wrong ▸ mem_insert_self ..)).elim
  exact mem_of_mem_erase (mem_of_mem_erase restored)

/-- Claim 11, including intersections of size three, which are excluded by
the clutter property. -/
theorem MinimalFailure.mixed_intersection {H : Hypergraph V} (h : MinimalFailure H) (fb : FourBoundary H)
    (a : Finset V) (ha : a ∈ H.edges) (b : Finset V) (hb : b ∈ H.edges)
    (sa : a.card=3) (sb : b.card=4) : (a∩b).card≤1 := by
  by_contra! many
  have upto := card_le_card (inter_subset_left (s₁:=a) (s₂:=b))
  have less : (a∩b).card<3 := by
    by_contra! larger
    have eq := eq_of_subset_of_card_le (inter_subset_left (s₁:=a) (s₂:=b)) (by omega)
    have contain : a⊆b := by rw [← eq]; exact inter_subset_right
    have ab := h.no_contained_edges ha hb contain
    rw [ab,sb] at sa
    omega
  obtain ⟨k⟩ := frame_of_overlap ha hb sa sb (by omega)
  exact k.no_third h fb (k.third_edge h fb)

/-- Claim 12. Any embedded bad graph would have a triple/quadruple overlap. -/
theorem MinimalFailure.no_embedded {H : Hypergraph V} (h : MinimalFailure H) (fb : FourBoundary H)
    (noPairs : ∀ e ∈ H.edges, e.card≠2) (F : Family V) : ¬ Embedded H F := by
  rintro ⟨sub,B,bad,edges,_⟩
  have old : B.edges⊆H.edges := edges ▸ sub
  obtain ⟨a,ha,b,hb,sa,sb,sc⟩ := bad.overlap_without_pairs (fun e he => noPairs e (old he))
  have bound := h.mixed_intersection fb a (old ha) b (old hb) sa sb
  omega

end SparseTuran.HY
