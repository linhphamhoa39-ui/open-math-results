import SparseTuran.SmallStructure.Cross
import SparseTuran.PackingSmall.Bridge

namespace SparseTuran.SmallStructure
open Finset Hypergraph PackingSmall Matching HY
variable {V : Type*} [DecidableEq V]

/-- Each point of D misses a unique one of its three edges. Any triple in
its six-point carrier meets this four-edge. -/
theorem hit_two_rows {R : Hypergraph V} (four : Uniform R.edges 4) {D : Family V}
    (iso : IsolatedModel R D) (tri : Triangle D) (A B : Finset V) (nonempty : A.Nonempty)
    (three : B.card=3) (aG : A ⊆ ground D) (bG : B ⊆ ground D) :
    ∃ T : Finset V, Hits D T ∧ T.card ≤ 2 ∧ ¬Disjoint A T ∧ ¬Disjoint B T := by
  obtain ⟨x,xA⟩ := nonempty
  let U := D.filter (x ∈ ·)
  have two : U.card=2 := tri.incidence (aG xA)
  have sz := card_sdiff_add_card_eq_card (filter_subset (x ∈ ·) D)
  change (D \ U).card + U.card = D.card at sz
  have num := tri.counts.1
  obtain ⟨e,only⟩ := card_eq_one.mp (show (D \ U).card=1 by omega)
  have ed : e ∈ D := (mem_sdiff.mp (only ▸ mem_singleton_self e : e ∈ D \ U)).1
  have eb : ¬ Disjoint e B := by
    intro dis
    have sub : e ∪ B ⊆ ground D := union_subset (fun _ hx => mem_biUnion.mpr ⟨e,ed,hx⟩) bG
    have sz := card_le_card sub
    rw [card_union_of_disjoint dis,four e (iso.sub ed),three,tri.counts.2] at sz
    omega
  obtain ⟨y,ye,yB⟩ := not_disjoint_iff.mp eb
  refine ⟨{x,y},?_,by simpa using card_insert_le x ({y} : Finset V),
    not_disjoint_iff.mpr ⟨x,xA,by simp⟩,not_disjoint_iff.mpr ⟨y,yB,by simp⟩⟩
  intro f hf
  by_cases xf : x ∈ f
  · exact ⟨x,xf,by simp⟩
  have out : f ∉ U := fun h => xf (mem_filter.mp h).2
  have eq : f=e := mem_singleton.mp (only ▸ mem_sdiff.mpr ⟨hf,out⟩)
  exact ⟨y,eq ▸ ye,by simp⟩

namespace Grid
variable {H : Hypergraph V} {s : V} (g : Grid H s)

def triple (i : Fin 4) := (g.edge i).erase s

theorem triple_card (four : Uniform H.edges 4) (i : Fin 4) : (g.triple i).card=3 :=
  row_uniform four s _ (mem_image_of_mem _ (g.edge_mem i))

theorem triples_image : univ.image g.triple = H.rows s := by
  change _ = (H.pencil s).image (·.erase s)
  rw [← g.edges_image,image_image]
  rfl

theorem mixed_block {m : ℕ} {C : Finset V} (bh : MixedBound V) (w : Witness m H)
    (mx : Maximum H C) (hs : s ∈ C) (small : C.card+1=m) (a b : Fin 4)
    (ne : a≠b) (shape : g.coreSlots C=row a ∪ row b) :
    ∃ D ∈ (H.delete C).triangles, ∀ i : Fin 4, i ≠ a → i ≠ b → g.triple i ⊆ ground D := by
  have ha : (g.coreSlots C ∩ row a).Nonempty := ⟨(a,0),by simp [shape,row]⟩
  obtain ⟨part,sub⟩ := g.slice bh w mx hs small a ha
  have size : (triangleSlots (g.coreSlots C) a).card=6 := by
    rw [shape]
    have all : ∀ a b : Fin 4, a ≠ b → (triangleSlots (row a ∪ row b) a).card=6 := by decide
    exact all a b ne
  have sum := slice_card part
  obtain ⟨T,only⟩ := card_eq_one.mp (show part.blocks.card=1 by omega)
  have inside : T ∈ grounds (H.delete C) := sub (only ▸ mem_singleton_self T)
  obtain ⟨D,hd,rfl⟩ := mem_image.mp inside
  have cover : (triangleSlots (g.coreSlots C) a).image g.point = ground D := by
    simpa [only] using part.covered
  refine ⟨D,hd,?_⟩
  intro i ia ib x hx
  obtain ⟨j,val⟩ := g.occurrence hx
  rw [← cover]
  exact mem_image.mpr ⟨(i,j),by simp [shape,triangleSlots,row,ia,ib],val⟩

theorem choose_core_pair {m : ℕ} {C : Finset V} (bh : MixedBound V) (w : Witness m H)
    (mx : Maximum H C) (hs : s ∈ C) (small : C.card+1=m) (a b : Fin 4) (ne : a≠b)
    (shape : g.coreSlots C=row a ∪ row b) :
    ∃ T, Hits (H.delete C).cubic.edges T ∧ T.card ≤ 6 ∧
      ¬Disjoint (g.triple a) T ∧ ¬Disjoint (g.triple b) T := by
  let Q := (H.delete C).cubic
  let u : Slot := (a,0)
  let t : Slot := (b,0)
  let q := g.point u
  let r := g.point t
  have hu : u ∈ g.coreSlots C := by simp [shape,row,u]
  have ht : t ∈ g.coreSlots C := by simp [shape,row,t]
  have qQ : q ∈ Q.vertices := (mem_filter.mp hu).2
  have rQ : r ∈ Q.vertices := (mem_filter.mp ht).2
  obtain ⟨order,size⟩ := small_core_sizes bh w (mx.reduction bh w) small
  change Q.vertices.card=16 at order
  change Q.edges.card=12 at size
  have qr : q ≠ r := by
    intro eq
    have same := g.full_core_unique bh w mx.1 hs (mem_filter.mp qQ).2 eq
    exact ne (congrArg Prod.fst same)
  have st := small_structure bh w (mx.reduction bh w) small
  have dq : Q.degree q = 3 := st.cubic_regular qQ
  have dr : Q.degree r = 3 := st.cubic_regular rQ
  have co := g.core_common_one bh w mx hs small t u ne.symm ht hu
  let J := Q.delete {q,r}
  have es : J.edges=deletePair Q.edges q r := by ext e; simp [J,Hypergraph.delete,deletePair,disjoint_insert_right]
  have deleted := five_edges_deleted Q.edges q r dq dr co
  have vs : ({q,r} : Finset V) ⊆ Q.vertices := insert_subset qQ (singleton_subset_iff.mpr rQ)
  have ord : J.vertices.card + 2 = Q.vertices.card := by simpa [J,Hypergraph.delete,qr] using card_sdiff_add_card_eq_card vs
  have four : Uniform Q.edges 4 := fun e he => H.delete_uniform C w.four _ (mem_filter.mp he).1
  have sub : J.Subcubic := fun z hz => (Q.degree_delete_le {q,r} z).trans (st.cubic_regular (mem_sdiff.mp hz).1).le
  have up := subcubic_four_bound bh (Q.delete_uniform _ four) sub
  change 12*J.τ ≤ 3*J.vertices.card+2*J.edges.card at up
  obtain ⟨Z,_,hit,tc⟩ := J.optimal
  have bs : ∃ Z, Meets (deletePair Q.edges q r) Z ∧ 12*Z.card ≤ 3*(16-2)+2*(deletePair Q.edges q r).card :=
    ⟨Z,(meets_iff_hits _ _).mpr (es ▸ hit),by rw [es] at up; omega⟩
  obtain ⟨T,hit,sz,qin,rin⟩ := compatible_pair Q.edges q r (n:=16) (t:=6) (by decide)
    (by omega) dq dr co bs
  exact ⟨T,(meets_iff_hits _ _).mp hit,sz,not_disjoint_iff.mpr ⟨q,g.point_mem u,qin⟩,
    not_disjoint_iff.mpr ⟨r,g.point_mem t,rin⟩⟩

end Grid
end SparseTuran.SmallStructure
