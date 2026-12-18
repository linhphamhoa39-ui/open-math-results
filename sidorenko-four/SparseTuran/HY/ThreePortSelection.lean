import SparseTuran.HY.BadLeaf
import SparseTuran.HY.BlockSplit

namespace SparseTuran.HY
open Finset
variable {V : Type*} [DecidableEq V]

/-- The disjoint-set case of Henning–Yeo Lemma 9(viii). -/
def ThreePairFlex (B : Hypergraph V) : Prop :=
  ∀ A C D : Finset V, A⊆B.vertices → C⊆B.vertices → D⊆B.vertices →
    A.card=2 → C.card=2 → D.card=2 → Disjoint A C → Disjoint A D → Disjoint C D →
    ∃ T : Finset V, Hits B.edges T ∧ T.card≤B.τ ∧ ¬Disjoint A T ∧ ¬Disjoint C T ∧ ¬Disjoint D T

def CoversTwo (B : Hypergraph V) (a b : Finset V) : Prop :=
  ∃ T : Finset V, Hits B.edges T ∧ T.card≤B.τ ∧ ¬Disjoint a T ∧ ¬Disjoint b T

omit [DecidableEq V] in
theorem CoversTwo.swap {B : Hypergraph V} {a b : Finset V} (h : CoversTwo B a b) : CoversTwo B b a := by
  obtain ⟨T,ht,z,x,y⟩ := h; exact ⟨T,ht,z,y,x⟩

private theorem forced_mark {B : Hypergraph V} {L : Family V} (root : Rooted B L) {d f : Finset V}
    (no : ¬ CoversTwo B d f) {x y : V} (xd : x∈d∩B.vertices) (yf : y∈f∩B.vertices) :
    {x,y} ∈ L := by
  by_contra bad
  obtain ⟨T,ht,tc,points⟩ := root.fits_pair _ (mem_inter.mp xd).2 _ (mem_inter.mp yf).2 bad
  exact no ⟨T,ht,tc,not_disjoint_iff.mpr ⟨x,(mem_inter.mp xd).1,points (by simp)⟩,
    not_disjoint_iff.mpr ⟨y,(mem_inter.mp yf).1,points (by simp)⟩⟩

private theorem two_out_of_three {B : Hypergraph V} {L : Family V} (root : Rooted B L) {a b c : Finset V}
    (an : (a∩B.vertices).Nonempty) (bn : (b∩B.vertices).Nonempty) (cn : (c∩B.vertices).Nonempty)
    (dis : Disjoint (b∩B.vertices) (c∩B.vertices)) : CoversTwo B a b ∨ CoversTwo B a c := by
  by_contra! fail
  obtain ⟨x,xr⟩ := an
  obtain ⟨y,yr⟩ := bn
  obtain ⟨z,zr⟩ := cn
  have m1 := forced_mark root (fun h => fail.1 h.swap) yr xr
  have m2 := forced_mark root (fun h => fail.2 h.swap) zr xr
  exact disjoint_left.mp dis yr (root.unique_partner m1 m2 ▸ zr)

private theorem singleton_of_failed {B : Hypergraph V} {L : Family V} (root : Rooted B L) {a b : Finset V}
    (an : (a∩B.vertices).Nonempty) (bn : (b∩B.vertices).Nonempty)
    (nc : ¬CoversTwo B a b) : ∃ x, a∩B.vertices={x} := by
  obtain ⟨x,xm⟩ := an
  obtain ⟨y,ym⟩ := bn
  refine ⟨x,Subset.antisymm ?_ (singleton_subset_iff.mpr xm)⟩
  intro z zm
  exact mem_singleton.mpr (root.unique_partner (forced_mark root nc zm ym) (forced_mark root nc xm ym))

/-- Two free boundary edges, with a single point of attachment on the first,
and the third boundary edge recorded separately. -/
structure PortChoice (H B : Hypergraph V) (f g c : Finset V) (b : V) : Prop where
  boundary_eq : boundary H B.edges={f,g,c}
  fg : f≠g
  fc : f≠c
  gc : g≠c
  only : f ∩ B.vertices = {b}
  free_f : FreeEdge H B f
  free_g : FreeEdge H B g

private theorem free_of_two {H B : Hypergraph V} {d f g : Finset V} (bd : boundary H B.edges={d,f,g})
    (cover : CoversTwo B f g) : FreeEdge H B d := by
  obtain ⟨S,hs,sc,fs,gs⟩ := cover
  refine ⟨S,hs,sc,?_⟩
  intro k hk
  obtain ⟨ne,mem⟩ := mem_erase.mp hk
  rw [bd] at mem
  rcases (mem_insert.mp mem).resolve_left ne with mem
  rcases mem_insert.mp mem with rfl|eq
  · exact not_disjoint_iff.mp fs
  · exact (mem_singleton.mp eq) ▸ not_disjoint_iff.mp gs

private theorem choose_single {H B : Hypergraph V} {L : Family V} (root : Rooted B L)
    {d f g : Finset V} (bd : boundary H B.edges={d,f,g}) (df : d≠f) (dg : d≠g) (fg : f≠g)
    (dn : (d∩B.vertices).Nonempty) (fn' : (f∩B.vertices).Nonempty) (gn : (g∩B.vertices).Nonempty)
    (dfd : Disjoint (d∩B.vertices) (f∩B.vertices)) (dgd : Disjoint (d∩B.vertices) (g∩B.vertices))
    (fgd : Disjoint (f∩B.vertices) (g∩B.vertices)) {b : V} (singleton : d ∩ B.vertices={b}) :
    ∃ u v w z, PortChoice H B u v w z := by
  have perm (u v w : Finset V) (eq : ({u,v,w} : Family V) = {d,f,g}) :
      boundary H B.edges={u,v,w} := bd.trans eq.symm
  have gap (u v w : Finset V) (eq : ({u,v,w} : Family V) = {d,f,g}) (fit : CoversTwo B v w) :=
    free_of_two (perm u v w eq) fit
  by_cases fit : CoversTwo B f g
  · have fd := free_of_two bd fit
    rcases two_out_of_three root dn fn' gn fgd with one|two
    · have free := gap g d f (by ext a; simp; tauto) one
      exact ⟨d,g,f,b,perm d g f (by ext a; simp; tauto),dg,df,fg.symm,singleton,fd,free⟩
    · have free := gap f d g (by ext a; simp; tauto) two
      exact ⟨d,f,g,b,bd,df,dg,fg,singleton,fd,free⟩
  · obtain ⟨z,single⟩ := singleton_of_failed root fn' gn fit
    have dF := (two_out_of_three root fn' gn dn dgd.symm).resolve_left fit
    have dG := (two_out_of_three root gn fn' dn dfd.symm).resolve_left (fun v => fit v.swap)
    exact ⟨f,g,d,z,perm f g d (by ext a; simp; tauto),fg,df.symm,dg.symm,single,
      gap f g d (by ext a; simp; tauto) dG,gap g f d (by ext a; simp; tauto) dF⟩

/-- A non-atomic bad block with three neighbours admits the port choice used
in the peeling argument. -/
theorem MinimalFailure.port_choice {H B : Hypergraph V} (m : MinimalFailure H)
    (bad : Bad B) (inside : B.edges⊆H.edges) (nonatom : ¬Atom B)
    (three : (boundary H B.edges).card=3) (flex : ThreePairFlex B) :
    ∃ f g c b, PortChoice H B f g c b := by
  obtain ⟨L,root⟩ := bad.rooted
  obtain ⟨d,e,f,de,df,ef,bd⟩ := card_eq_three.mp three
  have dm : d∈boundary H B.edges := by simp [bd]
  have em : e∈boundary H B.edges := by simp [bd]
  have fm : f∈boundary H B.edges := by simp [bd]
  have pts (g : Finset V) (gm : g∈boundary H B.edges) : (g∩B.vertices).Nonempty := by
    obtain ⟨z,zg,zr⟩ := not_disjoint_iff.mp (mem_filter.mp gm).2
    exact ⟨z,mem_inter.mpr ⟨zg,bad.full_support ▸ zr⟩⟩
  have apart (a b : Finset V) (am : a∈boundary H B.edges) (bm : b∈boundary H B.edges) (ab : a≠b) :
      Disjoint (a∩B.vertices) (b∩B.vertices) := by
    apply disjoint_left.mpr
    intro z za zb
    obtain ⟨az,zB⟩ := mem_inter.mp za
    obtain ⟨ha,ar⟩ := mem_sdiff.mp (mem_filter.mp am).1
    obtain ⟨hb,br⟩ := mem_sdiff.mp (mem_filter.mp bm).1
    have sub : insert a (insert b (B.pencil z)) ⊆ H.pencil z := insert_subset (mem_filter.mpr ⟨ha,az⟩)
      (insert_subset (mem_filter.mpr ⟨hb,(mem_inter.mp zb).1⟩) (filter_subset_filter _ inside))
    have lo := card_le_card sub
    have na : a ∉ B.pencil z := fun he => ar (mem_filter.mp he).1
    have nb : b ∉ B.pencil z := fun he => br (mem_filter.mp he).1
    simp [ab,na,nb] at lo
    have cap := m.admissible.degree _ (H.contained _ ha az)
    apply nonatom (bad.atom_of_leaf zB ?_)
    unfold Hypergraph.degree at *
    omega
  have a := apart d e dm em de
  have b := apart d f dm fm df
  have c := apart e f em fm ef
  by_cases ds : (d∩B.vertices).card=1
  · obtain ⟨z,single⟩ := card_eq_one.mp ds
    exact choose_single root bd de df ef (pts d dm) (pts e em) (pts f fm) a b c single
  by_cases es : (e∩B.vertices).card=1
  · obtain ⟨z,single⟩ := card_eq_one.mp es
    have perm : ({d,e,f} : Family V)={e,d,f} := by ext x; simp; tauto
    exact choose_single root (bd.trans perm) de.symm ef df (pts e em) (pts d dm) (pts f fm) a.symm c b single
  by_cases fs : (f∩B.vertices).card=1
  · obtain ⟨z,single⟩ := card_eq_one.mp fs
    have perm : ({d,e,f} : Family V)={f,d,e} := by ext x; simp; tauto
    exact choose_single root (bd.trans perm) df.symm ef.symm de (pts f fm) (pts d dm) (pts e em) b.symm c.symm a single
  have choose (g : Finset V) (mem : g∈boundary H B.edges) (notOne : (g∩B.vertices).card≠1) :
      ∃ A ⊆ g∩B.vertices, A.card=2 := by
    have positive := card_pos.mpr (pts g mem)
    exact exists_subset_card_eq (by omega)
  obtain ⟨A,sa,asz⟩ := choose d dm ds
  obtain ⟨C,sc,csz⟩ := choose e em es
  obtain ⟨D,sd,dsz⟩ := choose f fm fs
  obtain ⟨T,ht,tc,ta,tb,td⟩ := flex A C D (sa.trans inter_subset_right) (sc.trans inter_subset_right)
    (sd.trans inter_subset_right) asz csz dsz (a.mono sa sc) (b.mono sa sd) (c.mono sc sd)
  apply (m.critical.obstructs_boundary inside bad.full_support ⟨_,dm⟩ ht tc ?_).elim
  intro q hq
  rw [bd] at hq
  simp only [mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl
  · obtain ⟨z,za,zt⟩ := not_disjoint_iff.mp ta; exact ⟨z,(mem_inter.mp (sa za)).1,zt⟩
  · obtain ⟨z,zc,zt⟩ := not_disjoint_iff.mp tb; exact ⟨z,(mem_inter.mp (sc zc)).1,zt⟩
  · obtain ⟨z,zd,zt⟩ := not_disjoint_iff.mp td; exact ⟨z,(mem_inter.mp (sd zd)).1,zt⟩

end SparseTuran.HY
