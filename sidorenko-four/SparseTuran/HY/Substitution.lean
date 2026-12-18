import SparseTuran.HY.Ports

namespace SparseTuran.HY

open Finset
variable {V : Type*} [DecidableEq V]

/-- Replace an edge by an embedded hypergraph, retaining both sets of points. -/
def graft (P B : Hypergraph V) (a : Finset V) : Hypergraph V where
  vertices := P.vertices ∪ B.vertices
  edges := P.edges.erase a ∪ B.edges
  contained := by
    intro e he
    rcases mem_union.mp he with p|b
    · exact (P.contained e (mem_of_mem_erase p)).trans subset_union_left
    · exact (B.contained e b).trans subset_union_right
  nonempty := by
    intro e he
    rcases mem_union.mp he with p|b
    · exact P.nonempty e (mem_of_mem_erase p)
    · exact B.nonempty e b

omit [DecidableEq V] in
private theorem graph_eq {G H : Hypergraph V} (v : G.vertices = H.vertices)
    (e : G.edges = H.edges) : G = H := by cases G; cases H; congr

/-- The only possible shared edge is the two-point attachment itself. -/
private theorem outside_erased {P B : Hypergraph V} {a e : Finset V} (asz : a.card = 2)
    (apart : P.vertices ∩ B.vertices ⊆ a) (be : e ∈ B.edges) (sz : 2 ≤ e.card) :
    e ∉ P.edges.erase a := by
  intro he
  obtain ⟨ne,pe⟩ := mem_erase.mp he
  apply ne
  apply eq_of_subset_of_card_le (fun z hz => apart (mem_inter.mpr
    ⟨P.contained e pe hz,B.contained e be hz⟩))
  omega

private theorem join_graft_left {P D Q B : Hypergraph V} {a e f : Finset V} {x : V}
    (op : Join D Q B e f x) (asz : a.card = 2) (inside : a ⊆ D.vertices)
    (meet : P.vertices ∩ B.vertices ⊆ a) :
    Join (graft P D a) Q (graft P B a) e f x := by
  have dv : D.vertices ⊆ B.vertices := fun _ hz => op.vertices ▸ mem_insert_of_mem (mem_union_left _ hz)
  have qv : Q.vertices ⊆ B.vertices := fun _ hz => op.vertices ▸ mem_insert_of_mem (mem_union_right _ hz)
  have nd := outside_erased asz ((Finset.inter_subset_inter (Subset.refl P.vertices) dv).trans meet) op.left_mem op.left_size.ge
  have dp : Disjoint P.vertices Q.vertices := by
    apply disjoint_left.mpr
    intro z p q
    exact disjoint_left.mp op.apart (inside (meet (mem_inter.mpr ⟨p,qv q⟩))) q
  have absent : x ∉ P.vertices := by
    intro p
    have xb : x ∈ B.vertices := op.vertices ▸ mem_insert_self ..
    exact op.fresh (mem_union_left _ (inside (meet (mem_inter.mpr ⟨p,xb⟩))))
  refine ⟨disjoint_union_left.mpr ⟨dp,op.apart⟩,mem_union_right _ op.left_mem,op.right_mem,
    op.left_size,op.right_size,?_,?_,?_⟩
  · change x ∉ (P.vertices ∪ D.vertices) ∪ Q.vertices
    simpa only [union_assoc,mem_union,not_or] using And.intro absent (show x ∉ D.vertices ∧ x ∉ Q.vertices by simpa using op.fresh)
  · change P.vertices ∪ B.vertices = insert x ((P.vertices ∪ D.vertices) ∪ Q.vertices)
    rw [op.vertices,union_insert,union_assoc]
  · change P.edges.erase a ∪ B.edges = insert (e ∪ f) (insert (insert x e)
      (insert (insert x f) ((P.edges.erase a ∪ D.edges).erase e ∪ Q.edges.erase f)))
    rw [op.edges,erase_union_distrib,erase_eq_of_not_mem nd]
    simp only [union_insert,union_assoc]

/-- Replacing any two-edge of a bad graph by a rooted bad graph, attached at one of
its original pairs, again gives a bad graph. -/
theorem Rooted.graft_bad {B : Hypergraph V} {L : Family V} (root : Rooted B L)
    (P : Hypergraph V) (hP : Bad P) (a : Finset V) (pa : a ∈ P.edges) (mark : a ∈ L)
    (meet : P.vertices ∩ B.vertices ⊆ a) : Bad (graft P B a) := by
  induction root with
  | @atom B b sz verts edges =>
    have eq : a = b := mem_singleton.mp mark
    have same : graft P B a = P := by
      apply graph_eq
      · change P.vertices ∪ B.vertices = P.vertices
        rw [verts,← eq,union_eq_left.mpr (P.contained a pa)]
      · change P.edges.erase a ∪ B.edges = P.edges
        rw [edges,← eq]; ext d; by_cases hd : d = a
        · subst d; simp [pa]
        · simp [hd]
    rw [same]; exact hP
  | @fork D B L e x y rd op ih =>
    have dsub : D.vertices ⊆ B.vertices := fun _ hz =>
      op.vertices ▸ mem_insert_of_mem (mem_insert_of_mem hz)
    have meetD := (Finset.inter_subset_inter (Subset.refl P.vertices) dsub).trans meet
    have old := ih mark meetD
    obtain ⟨asz,ad⟩ := rd.pair a mark
    have minsz : 2 ≤ e.card := by rcases op.size with h|h <;> omega
    have outside := outside_erased asz meetD op.member minsz
    have freshP (z : V) (zb : z ∈ B.vertices) (fresh : z ∉ D.vertices) : z ∉ P.vertices :=
      fun p => fresh (ad (meet (mem_inter.mpr ⟨p,zb⟩)))
    apply Bad.fork old (e:=e) (x:=x) (y:=y)
    constructor
    · exact mem_union_right _ op.member
    · exact op.size
    · exact fun h => (mem_union.mp h).elim
        (freshP x (op.vertices ▸ mem_insert_self ..) op.left_new) op.left_new
    · exact fun h => (mem_union.mp h).elim
        (freshP y (op.vertices ▸ mem_insert_of_mem (mem_insert_self ..)) op.right_new) op.right_new
    · exact op.distinct
    · change P.vertices ∪ B.vertices = insert x (insert y (P.vertices ∪ D.vertices))
      simp only [op.vertices,union_insert]
    · change P.edges.erase a ∪ B.edges = insert {x,y} (insert (insert x e)
        (insert (insert y e) ((P.edges.erase a ∪ D.edges).erase e)))
      simp only [op.edges,erase_union_distrib,erase_eq_of_not_mem outside,union_insert]
  | @join D Q B L R e f x rd rq op ihd ihq =>
    rcases mem_union.mp mark with qa|qa
    · obtain ⟨asz,ad⟩ := rd.pair a qa
      have dv : D.vertices ⊆ B.vertices := fun _ hz =>
        op.vertices ▸ mem_insert_of_mem (mem_union_left _ hz)
      exact .join (ihd qa ((Finset.inter_subset_inter (Subset.refl P.vertices) dv).trans meet)) rq.bad
        (join_graft_left op asz ad meet)
    · obtain ⟨asz,aq⟩ := rq.pair a qa
      have qv : Q.vertices ⊆ B.vertices := fun _ hz =>
        op.vertices ▸ mem_insert_of_mem (mem_union_right _ hz)
      exact .join (ihq qa ((Finset.inter_subset_inter (Subset.refl P.vertices) qv).trans meet)) rd.bad
        (join_graft_left op.opposite asz aq meet)

end SparseTuran.HY
