import SparseTuran.HY.BadTransversal

namespace SparseTuran.HY

open Finset
variable {V : Type*} [DecidableEq V]

/-- Edge contribution in the Henning–Yeo potential. The theorem restricts
edge sizes to two, three, and four. -/
def edgeWeight (size : ℕ) : ℕ := if size = 2 then 10 else if size = 3 then 6 else 4

def weight (H : Hypergraph V) : ℕ := 6 * H.vertices.card + ∑ e ∈ H.edges, edgeWeight e.card

omit [DecidableEq V] in
private lemma absent {G : Hypergraph V} {z : V} (hz : z ∉ G.vertices)
    {t : Finset V} (ht : z ∈ t) : t ∉ G.edges := fun hm => hz (G.contained _ hm ht)

private lemma fork_sum {P H : Hypergraph V} {e : Finset V} {x y : V}
    (op : Fork P H e x y) (g : ℕ → ℕ) :
    (∑ t ∈ H.edges, g t.card) + g e.card =
      (∑ t ∈ P.edges, g t.card) + g 2 + 2*g (e.card+1) := by
  have hx : x ∉ e := fun h => op.left_new (P.contained _ op.member h)
  have hy : y ∉ e := fun h => op.right_new (P.contained _ op.member h)
  have ax : insert x e ∉ P.edges := absent op.left_new (mem_insert_self ..)
  have ay : insert y e ∉ P.edges := absent op.right_new (mem_insert_self ..)
  have ap : {x,y} ∉ P.edges := absent op.left_new (mem_insert_self ..)
  have neqXY : insert x e ≠ insert y e := by
    intro he
    have : x ∈ insert y e := he ▸ mem_insert_self x e
    simp [op.distinct,hx] at this
  have n1 : ({x,y} : Finset V) ≠ insert x e := by
    intro he
    have : y ∈ insert x e := he ▸ (by simp : y ∈ ({x,y} : Finset V))
    simp [op.distinct.symm,hy] at this
  have n2 : ({x,y} : Finset V) ≠ insert y e := by
    intro he
    have : x ∈ insert y e := he ▸ (by simp : x ∈ ({x,y} : Finset V))
    simp [op.distinct,hx] at this
  have before := sum_erase_add P.edges (fun t => g t.card) op.member
  dsimp only at before
  rw [op.edges]
  simp [sum_insert,ax,ay,ap,neqXY,n1,n2,op.distinct,hx,hy]
  omega

private lemma join_sum {P Q H : Hypergraph V} {e f : Finset V} {x : V}
    (op : Join P Q H e f x) (g : ℕ → ℕ) :
    (∑ t ∈ H.edges, g t.card) + g 2 + g 2 =
      (∑ t ∈ P.edges, g t.card) + (∑ t ∈ Q.edges, g t.card) + g 4 + 2*g 3 := by
  have ev := P.contained _ op.left_mem
  have fv := Q.contained _ op.right_mem
  have dis := op.apart.mono ev fv
  have apartE : Disjoint (P.edges.erase e) (Q.edges.erase f) := by
    apply disjoint_left.mpr
    intro z zl zr
    have hp := mem_of_mem_erase zl
    have hq := mem_of_mem_erase zr
    obtain ⟨u,hu⟩ := P.nonempty _ hp
    exact disjoint_left.mp op.apart (P.contained _ hp hu) (Q.contained _ hq hu)
  have xp : x ∉ P.vertices := fun h => op.fresh (mem_union_left _ h)
  have xq : x ∉ Q.vertices := fun h => op.fresh (mem_union_right _ h)
  have xe : x ∉ e := fun h => xp (ev h)
  have xf : x ∉ f := fun h => xq (fv h)
  have exc (a : Finset V) (ha : x ∈ a) : a ∉ P.edges.erase e ∪ Q.edges.erase f := by
    intro hi
    exact (mem_union.mp hi).elim (fun h => absent xp ha (mem_of_mem_erase h))
      (fun h => absent xq ha (mem_of_mem_erase h))
  have plain : e ∪ f ∉ P.edges.erase e ∪ Q.edges.erase f := by
    intro h
    obtain ⟨u,hu⟩ := P.nonempty _ op.left_mem
    obtain ⟨v,hv⟩ := Q.nonempty _ op.right_mem
    rcases mem_union.mp h with hl|hr
    · exact disjoint_left.mp op.apart (P.contained _ (mem_of_mem_erase hl) (mem_union_right _ hv)) (fv hv)
    · exact disjoint_left.mp op.apart (ev hu) (Q.contained _ (mem_of_mem_erase hr) (mem_union_left _ hu))
  have d1 : insert x e ≠ insert x f := by
    intro h
    obtain ⟨u,hu⟩ := P.nonempty _ op.left_mem
    have he : e = f := by simpa [xe,xf] using congrArg (fun z : Finset V => z.erase x) h
    exact disjoint_left.mp dis hu (he ▸ hu)
  have d2 (a : Finset V) : e ∪ f ≠ insert x a := by
    intro h
    have : x ∈ e ∪ f := h.symm ▸ mem_insert_self x a
    simp [xe,xf] at this
  have befP := sum_erase_add P.edges (fun t => g t.card) op.left_mem
  have befQ := sum_erase_add Q.edges (fun t => g t.card) op.right_mem
  dsimp only at befP befQ
  rw [op.left_size] at befP
  rw [op.right_size] at befQ
  have c4 : (e ∪ f).card = 4 := by rw [card_union_of_disjoint dis,op.left_size,op.right_size]
  rw [op.edges, sum_insert (by simp only [mem_insert]; exact fun h => h.elim (d2 e) (fun hh => hh.elim (d2 f) plain)),
    sum_insert (by simp only [mem_insert]; exact fun h => h.elim d1 (exc _ (mem_insert_self ..))),
    sum_insert (exc _ (mem_insert_self ..)),sum_union apartE]
  simp only [c4,card_insert_of_not_mem xe,card_insert_of_not_mem xf,op.left_size,op.right_size]
  norm_num
  omega

/-- Every recursively generated exception achieves equality with its two-unit correction. -/
theorem Bad.exact {H : Hypergraph V} (h : Bad H) : 24 * H.τ = weight H + 2 := by
  induction h with
  | atom ha =>
    have ht := ha.tau
    obtain ⟨e,he,hv,hd⟩ := ha
    simp [weight,ht,hv,hd,he,edgeWeight]
  | fork hp op ih =>
    have hv : _ := op.vertices
    have count := fork_sum op edgeWeight
    have ht := op.tau
    simp only [weight] at ih ⊢
    rw [hv]
    simp [op.distinct,op.left_new,op.right_new]
    rcases op.size with h|h <;> simp [h,edgeWeight] at count <;> simp [edgeWeight] at ih ⊢ <;> omega
  | join hp hq op ihp ihq =>
    have count := join_sum op edgeWeight
    have ht := op.tau
    simp only [weight] at ihp ihq ⊢
    rw [op.vertices,card_insert_of_not_mem op.fresh,card_union_of_disjoint op.apart]
    simp [edgeWeight] at count ihp ihq ⊢
    omega

end SparseTuran.HY
