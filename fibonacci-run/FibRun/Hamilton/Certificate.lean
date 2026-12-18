import FibRun.Hamilton.Host
import FibRun.Hamilton.Small

namespace FibRun.Hamilton

def vertexOf (n : ℕ) (x : ℤ) : Label n :=
  if h : x ∈ Z (n+2) then ⟨x,h⟩ else ⟨0,mem_Z.mpr (legal_zero _)⟩

theorem vertex_val {n x} (h : x ∈ Z (n+2)) : (vertexOf n x).val=x := by simp [vertexOf,h]

theorem label_map_val {n} {xs : List ℤ} (inside : ∀ x∈xs,x∈Z (n+2)) :
    (xs.map (vertexOf n)).map Subtype.val=xs := by
  rw [List.map_map]
  conv_rhs => rw [←List.map_id xs]
  apply List.map_congr_left; exact fun x hx=>vertex_val (inside x hx)

theorem label_chain {n} {xs : List ℤ} (inside : ∀ x∈xs,x∈Z (n+2)) (path : xs.Chain' BitEdge) :
    (xs.map (vertexOf n)).Chain' (labelGraph n).Adj := by
  apply (List.chain'_map _).mpr
  apply (List.Chain'.iff_mem.mp path).imp
  intro x y h
  change BitEdge (vertexOf n x).val (vertexOf n y).val
  simpa only [vertex_val (inside x h.1),vertex_val (inside y h.2.1)] using h.2.2

theorem label_nodup {n} {xs : List ℤ} (inside : ∀ x∈xs,x∈Z (n+2)) (hd : xs.Nodup) :
    (xs.map (vertexOf n)).Nodup :=
  List.Nodup.of_map Subtype.val ((label_map_val inside).symm ▸ hd)

theorem label_all {n} {xs : List ℤ} (covers : ∀ x∈Z (n+2),x∈xs) :
    ∀ v : Label n,v∈xs.map (vertexOf n) := by
  intro v; exact List.mem_map.mpr ⟨v.val,covers _ v.property,Subtype.ext (vertex_val v.property)⟩

private theorem walk_of_chain {α : Type*} (G : SimpleGraph α) (a b : α) (ys : List α)
    (p : (a::(ys++[b])).Chain' G.Adj) : ∃ w : G.Walk a b,w.support=a::(ys++[b]) := by
  induction ys generalizing a with
  | nil => exact ⟨.cons (List.chain'_cons.mp p).1 .nil,rfl⟩
  | cons y ys ih =>
    obtain ⟨w,hw⟩ := ih y (List.chain'_cons.mp p).2
    exact ⟨.cons (List.chain'_cons.mp p).1 w,by simp [hw]⟩

/-- A simple closed list containing every vertex gives mathlib's Hamiltonian cycle. -/
theorem hamiltonian_of_certificate {α : Type*} [DecidableEq α] [Fintype α]
    (G : SimpleGraph α) {xs : List α} (hd : xs.Nodup) (covers : ∀ x,x∈xs)
    (hc : (xs++xs.take 1).Chain' G.Adj) (hl : 3≤xs.length) : G.IsHamiltonian := by
  intro _
  obtain ⟨a,b,c,ys,rfl⟩ : ∃ a b c ys,xs=a::b::c::ys := by
    rcases xs with _|⟨a,xs⟩ <;> [simp at hl;skip]
    rcases xs with _|⟨b,xs⟩ <;> [simp at hl;skip]
    rcases xs with _|⟨c,ys⟩ <;> [simp at hl;exact ⟨_,_,_,_,rfl⟩]
  obtain ⟨ha,ht⟩ := List.nodup_cons.mp hd
  obtain ⟨hb,_⟩ := List.nodup_cons.mp ht
  have hab : a≠b := fun e=>ha (by simp [e])
  have hac : a≠c := fun e=>ha (by simp [e])
  have h₁ := List.chain'_cons.mp hc
  have h₂ := List.chain'_cons.mp h₁.2
  obtain ⟨p,hp⟩ := walk_of_chain G c a ys h₂.2
  let q := SimpleGraph.Walk.cons h₂.1 p
  have hq : q.support=(b::c::ys)++[a] := by simp [q,hp]
  have hpath : q.IsPath := SimpleGraph.Walk.IsPath.mk' (by rw [hq];simpa using (List.nodup_append_comm.mp (show ([a]++(b::c::ys)).Nodup from hd)))
  have hcut : s(a,b) ∉ q.edges := by
    intro e
    rw [show q.edges=s(b,c)::p.edges from rfl,List.mem_cons] at e
    rcases e with e|e
    · rcases Sym2.eq_iff.mp e with ⟨h,_⟩|⟨h,_⟩ <;> contradiction
    · have hmem := p.snd_mem_support_of_mem_edges e
      rw [hp] at hmem
      simp only [List.cons_append,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hmem
      rcases hmem with h|h|h
      · exact hb (by simp [h])
      · exact hb (by simp [h])
      · exact hab h.symm
  refine ⟨a,.cons h₁.1 q,?_⟩
  apply SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one.mpr
  refine ⟨(SimpleGraph.Walk.cons_isCycle_iff q h₁.1).mpr ⟨hpath,hcut⟩,?_⟩
  intro x
  change q.support.count x=1
  apply List.count_eq_one_of_mem hpath.support_nodup
  rw [hq]
  simpa [or_comm,or_left_comm,or_assoc] using covers x

theorem host_of_certificate {n : ℕ} {xs : List ℤ} (cert : Small.certificate n xs) :
    (hostGraph n).IsHamiltonian := by
  obtain ⟨perm,chain,len⟩ := cert
  have inside : ∀ x∈xs,x∈Z (n+2) := fun _ h=>perm.mem_iff.mp h
  apply host_of_label
  apply hamiltonian_of_certificate _ (label_nodup inside (perm.nodup_iff.mpr (nodup_Z _)))
    (label_all (fun _ h=>perm.mem_iff.mpr h))
  · rw [←List.map_take,←List.map_append]; apply label_chain _ chain
    intro x hx; rcases List.mem_append.mp hx with h|h
    · exact inside _ h
    · exact inside _ (List.mem_of_mem_take h)
  · simpa using len

end FibRun.Hamilton
