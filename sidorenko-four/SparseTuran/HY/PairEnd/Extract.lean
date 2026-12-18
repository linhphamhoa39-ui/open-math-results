import SparseTuran.HY.PairEnd.Frame
import SparseTuran.HY.BadValence

namespace SparseTuran.HY
open Finset Hypergraph Terminal
variable {V : Type*} [DecidableEq V] {H : Hypergraph V}

private theorem embedded_pair {e : Finset V} (he : e ∈ H.edges) (size : e.card=2) :
    Embedded H {e} := by
  let B : Hypergraph V := ⟨e,{e},fun _ hf => mem_singleton.mp hf ▸ Subset.rfl,
    fun _ hf => mem_singleton.mp hf ▸ H.nonempty _ he⟩
  exact ⟨singleton_subset_iff.mpr he,B,.atom ⟨e,size,rfl,rfl⟩,rfl,by simp [B,support]⟩

private theorem cubic_endpoint (h : MinimalFailure H) {u v : V} (uv : u≠v) (edge : {u,v} ∈ H.edges) :
    H.degree u=3 ∨ H.degree v=3 := by
  let e : Finset V := {u,v}
  have ue : u∈e := mem_insert_self ..
  have ve : v∈e := by simp [e]
  have sz : e.card=2 := by simp [e,uv]
  have high := h.three_of_embedded {e} (embedded_pair edge sz)
  have sub : boundary H {e} ⊆ (H.pencil u).erase e ∪ (H.pencil v).erase e := by
    intro f hf
    obtain ⟨outside,touch⟩ := mem_filter.mp hf
    obtain ⟨inH,out⟩ := mem_sdiff.mp outside
    have ne : f≠e := fun eq => out (mem_singleton.mpr eq)
    obtain ⟨z,zf,zs⟩ := not_disjoint_iff.mp touch
    have zv : z=u ∨ z=v := by simpa [support,e] using zs
    rcases zv with rfl|rfl
    · exact mem_union_left _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨inH,zf⟩⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨inH,zf⟩⟩)
  have upper := (card_le_card sub).trans (card_union_le ..)
  have du := card_erase_add_one (mem_filter.mpr ⟨edge,ue⟩ : e∈H.pencil u)
  have dv := card_erase_add_one (mem_filter.mpr ⟨edge,ve⟩ : e∈H.pencil v)
  have pu := h.admissible.degree u (H.contained _ edge ue)
  have pv := h.admissible.degree v (H.contained _ edge ve)
  change ((H.pencil u).erase e).card + 1 = (H.pencil u).card at du
  change ((H.pencil v).erase e).card + 1 = (H.pencil v).card at dv
  unfold degree at pu pv ⊢
  omega

/-- A low-boundary block after removing x must touch both quadruples. It
avoids the original two-edge by Claim 6, so its original boundary is three. -/
private theorem contact (h : MinimalFailure H) {x y : V} {a b : Finset V} (xy : x≠y)
    (edge : {x,y} ∈ H.edges) (pen : H.pencil x={{x,y},a,b}) {F : Family V}
    (emb : Embedded (H.delete {x}) F) (low : (boundary (H.delete {x}) F).card≤1) :
    (boundary (H.delete {x}) F).card=1 ∧ (boundary H F).card=3 ∧
    Disjoint (support F) {x,y} ∧ ¬ Disjoint (support F) a ∧ ¬ Disjoint (support F) b := by
  let J := H.delete {x}
  have old : Embedded H F := ⟨emb.1.trans (filter_subset ..),emb.2⟩
  have lb := h.three_of_embedded F old
  obtain ⟨B,bad,edges,verts⟩ := emb.2
  have es : B.edges ⊆ H.edges := edges ▸ old.1
  have no : ({x,y} : Finset V) ∉ B.edges := by
    intro mem
    have hm := emb.1 (edges ▸ mem)
    exact disjoint_left.mp (mem_filter.mp hm).2 (mem_insert_self ..) (mem_singleton_self x)
  have away : Disjoint (support F) {x,y} := verts ▸ (h.pair_avoids_bad bad es edge (by simp [xy]) no).symm
  let A := boundary J F
  have cover : boundary H F ⊆ insert a (insert b A) := by
    intro e he
    obtain ⟨md,hit⟩ := mem_filter.mp he
    obtain ⟨inH,out⟩ := mem_sdiff.mp md
    by_cases xe : x ∈ e
    · have pe : e ∈ H.pencil x := mem_filter.mpr ⟨inH,xe⟩
      rw [pen] at pe
      rcases mem_insert.mp pe with eq|pe
      · exact (hit (eq ▸ away.symm)).elim
      · rcases mem_insert.mp pe with ea|eb
        · exact mem_insert.mpr (.inl ea)
        · exact mem_insert_of_mem (mem_insert.mpr (.inl (mem_singleton.mp eb)))
    · have ke : e∈J.edges := mem_filter.mpr ⟨inH,disjoint_singleton_right.mpr xe⟩
      exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ke,out⟩,hit⟩))
  have num := card_le_card cover
  have n1 := card_insert_le a (insert b A)
  have n2 := card_insert_le b A
  change A.card≤1 at low
  have aMem : a ∈ boundary H F := by
    by_contra miss
    have small : boundary H F ⊆ insert b A := fun _ he =>
      (mem_insert.mp (cover he)).resolve_left (fun eq => miss (eq ▸ he))
    have := card_le_card small
    omega
  have bMem : b ∈ boundary H F := by
    by_contra miss
    have small : boundary H F ⊆ insert a A := by
      intro e he
      rcases mem_insert.mp (cover he) with ea|left
      · exact mem_insert.mpr (.inl ea)
      · exact mem_insert_of_mem ((mem_insert.mp left).resolve_left (fun eq => miss (eq ▸ he)))
    have := card_le_card small
    have := card_insert_le a A
    omega
  refine ⟨by change A.card=1; omega,by omega,away,?_,?_⟩
  · exact fun d => (mem_filter.mp aMem).2 d.symm
  · exact fun d => (mem_filter.mp bMem).2 d.symm

/-- The only dependency on Claim 7 in the reduction to the two satellite
edges is the classification of original three-boundary blocks as atoms. -/
def ThreeAtoms (H : Hypergraph V) : Prop :=
  ∀ B : Hypergraph V, Bad B → B.edges ⊆ H.edges → (boundary H B.edges).card=3 → Atom B

private theorem extract_at (h : MinimalFailure H) (three : ThreeAtoms H)
    {x y : V} (xy : x≠y) (edge : {x,y} ∈ H.edges) (deg : H.degree x=3) : Nonempty (PairEnd H) := by
  classical
  let e : Finset V := {x,y}
  let J := H.delete {x}
  have xe : x∈e := mem_insert_self ..
  have sz : e.card=2 := by simp [e,xy]
  have pe : e∈H.pencil x := mem_filter.mpr ⟨edge,xe⟩
  have drop := card_erase_add_one pe
  change (H.pencil x).card=3 at deg
  obtain ⟨a,b,ab,pair⟩ := card_eq_two.mp (show ((H.pencil x).erase e).card=2 by omega)
  have get (d) (hd : d ∈ ({a,b} : Family V)) : d≠e ∧ d∈H.edges ∧ x∈d := by
    obtain ⟨ne,mem⟩ := mem_erase.mp (pair ▸ hd : d ∈ (H.pencil x).erase e)
    exact ⟨ne,(mem_filter.mp mem).1,(mem_filter.mp mem).2⟩
  obtain ⟨ae,ha,xa⟩ := get a (mem_insert_self ..)
  obtain ⟨be,hb,xb⟩ := get b (by simp)
  have sa := h.pair_cubic edge ha sz ae.symm xe xa deg
  have sb := h.pair_cubic edge hb sz be.symm xe xb deg
  have pen : H.pencil x={e,a,b} := by rw [← pair,insert_erase pe]
  have bill := h.pencil_bill (H.contained e edge xe)
  rw [pen] at bill
  simp [edgeSum,ae.symm,be.symm,ab,sa,sb,sz,edgeWeight] at bill
  have zero : b0 J=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_not_mem
    intro F hf
    obtain ⟨inc,ex,zero⟩ := mem_blocks.mp hf
    have one := (contact h xy edge pen ⟨inc,ex⟩ (by change (boundary J F).card≤1; omega)).1
    change (boundary J F).card=1 at one
    omega
  have bound : 2 ≤ b1 J := by change _ ≤ 22+(2*b0 J+b1 J) at bill; omega
  have nonempty : (packings J 1).Nonempty := ⟨∅,mem_packings.mpr (by simp)⟩
  obtain ⟨M,hm,eq⟩ := exists_mem_eq_sup (packings J 1) nonempty Finset.card
  change b1 J=M.card at eq
  obtain ⟨N,within,count⟩ := exists_subset_card_eq (s:=M) (show 2≤M.card by omega)
  obtain ⟨F,G,fg,ns⟩ := card_eq_two.mp count
  have fM : F∈M := within (ns ▸ mem_insert_self ..)
  have gM : G∈M := within (ns ▸ (by simp : G ∈ ({F,G} : Finset (Family V))))
  have extract (B : Family V) (bm : B ∈ M) :
      ∃ d : Finset V, B={d} ∧ d∈H.edges ∧ d.card=2 ∧ Disjoint d e ∧
        ¬ Disjoint d a ∧ ¬ Disjoint d b ∧ (boundary H {d}).card=3 := by
    obtain ⟨sub,ex,bc⟩ := mem_blocks.mp ((mem_packings.mp hm).1 bm)
    obtain ⟨_,size,away,la,lb⟩ := contact h xy edge pen ⟨sub,ex⟩ (by change (boundary J B).card≤1; omega)
    obtain ⟨Q,bad,edges,verts⟩ := ex
    have orig : B ⊆ H.edges := sub.trans (filter_subset ..)
    obtain ⟨d,wd,_,only⟩ := three Q bad (edges ▸ orig) (edges ▸ size)
    have shape : B={d} := edges.symm.trans only
    have sup : support B = d := by simp [shape,support]
    exact ⟨d,shape,orig (shape ▸ mem_singleton_self _),wd,sup ▸ away,sup ▸ la,sup ▸ lb,shape ▸ size⟩
  obtain ⟨d,fd,dh,ds,da,dl,dr,dc⟩ := extract F fM
  obtain ⟨f,gf,fh,fs,fa,fl,fr,fc⟩ := extract G gM
  have apart := (mem_packings.mp hm).2 F fM G gM fg
  simp [fd,gf,support] at apart
  let D : Fin 2 → Finset V := ![d,f]
  refine ⟨⟨x,y,a,b,D,xy,edge,pen,ha,hb,sa,sb,ab,?_,?_,apart,?_,?_,?_,?_⟩⟩
  all_goals intro i; fin_cases i <;> assumption

theorem PairEnd.of_two_edge (h : MinimalFailure H) (three : ThreeAtoms H) {e : Finset V}
    (he : e∈H.edges) (sz : e.card=2) : Nonempty (PairEnd H) := by
  obtain ⟨u,v,uv,rfl⟩ := card_eq_two.mp sz
  rcases cubic_endpoint h uv he with left|right
  · exact extract_at h three uv he left
  · exact extract_at h three uv.symm (by simpa [pair_comm v u] using he) right

end SparseTuran.HY
