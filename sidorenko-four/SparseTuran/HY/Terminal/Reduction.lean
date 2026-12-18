import SparseTuran.HY.Terminal.Patch

namespace SparseTuran.HY.Terminal

open Finset

variable {V : Type*} [DecidableEq V]

def lost (H : Hypergraph V) (X : Finset V) := H.edges \ (H.delete X).edges
def damage (Y e : Finset V) := edgeWeight (e \ Y).card - edgeWeight e.card

def Room (H : Hypergraph V) (X Y : Finset V) :=
  ∀ e ∈ (H.delete X).edges, 2 ≤ (e \ Y).card

def Room.can {H : Hypergraph V} {X Y : Finset V} (hr : Room H X Y) : H.CanReduce X Y :=
  fun e he dis => card_pos.mp (by have := hr e (mem_filter.mpr ⟨he,dis⟩); omega)

def reduced (H : Hypergraph V) (X Y : Finset V) (r : Room H X Y) := H.reduce X Y r.can

private theorem adm_reduced {H : Hypergraph V} (adm : Admissible H) (X Y : Finset V)
    (r : Room H X Y) : Admissible (reduced H X Y r) := by
  refine ⟨?_,?_⟩
  · intro f hf
    obtain ⟨e,he,rfl⟩ := mem_image.mp hf
    exact ⟨r e he,(card_le_card sdiff_subset).trans (adm.edge_size e (mem_filter.mp he).1).2⟩
  · intro v hv
    exact (H.degree_reduce_le X Y r.can v).trans (adm.degree v (mem_sdiff.mp (mem_sdiff.mp hv).1).1)

theorem erase_injective {H : Hypergraph V} (lin : Linear H) (X Y : Finset V) (r : Room H X Y) :
    Set.InjOn (fun e => e \ Y) (H.delete X).edges := by
  intro e he f hf eq
  change e \ Y = f \ Y at eq
  by_contra n
  have sub : e \ Y ⊆ e ∩ f := fun _ hx => mem_inter.mpr
    ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp (eq ▸ hx : _ ∈ f \ Y)).1⟩
  have small := lin e (mem_filter.mp he).1 f (mem_filter.mp hf).1 n
  have big := r e he
  have le := card_le_card sub
  omega

/-- Size, transversal and uncorrected weight accounting for a select/forbid
step. The estimates can be composed for two consecutive reductions. -/
theorem reduction_stats {H : Hypergraph V} (adm : Admissible H) (lin : Linear H)
    (X Y : Finset V) (sub : X∪Y ⊆ H.vertices) (used : (X∪Y).Nonempty)
    (r : Room H X Y) :
    let K := reduced H X Y r
    Admissible K ∧ size K < size H ∧ H.τ ≤ K.τ + X.card ∧
      weight K + 6*(X∪Y).card + edgeSum (lost H X) ≤
        weight H + ∑ e ∈ (H.delete X).edges, damage Y e := by
  let K := reduced H X Y r
  have keys : K.vertices = H.vertices \ (X∪Y) := by
    ext v
    simp [K,reduced,Hypergraph.reduce]
    tauto
  have order := card_sdiff_add_card_eq_card sub
  rw [← keys] at order
  have pos := card_pos.mpr used
  have ec : K.edges.card ≤ H.edges.card := H.size_reduce_le X Y r.can
  have smaller : size K < size H := by unfold size; omega
  have t := H.tau_reduce X Y r.can
  change H.τ ≤ X.card + K.τ at t
  have earn : edgeSum (lost H X) + edgeSum (H.delete X).edges = edgeSum H.edges := by
    have hs : (H.delete X).edges ⊆ H.edges := filter_subset _ _
    have dis : Disjoint (lost H X) (H.delete X).edges := disjoint_sdiff.symm
    unfold edgeSum
    rw [← sum_union dis,show lost H X ∪ (H.delete X).edges = H.edges from sdiff_union_of_subset hs]
  have moved : edgeSum K.edges ≤ edgeSum (H.delete X).edges +
      ∑ e ∈ (H.delete X).edges, damage Y e := by
    change (∑ f ∈ ((H.delete X).edges.image (· \ Y)), edgeWeight f.card) ≤ _
    rw [sum_image (erase_injective lin X Y r)]
    unfold edgeSum
    rw [← sum_add_distrib]
    exact sum_le_sum (fun e _ => by unfold damage; omega)
  refine ⟨adm_reduced adm X Y r,smaller,by change H.τ ≤ K.τ + X.card; omega,?_⟩
  change 6*K.vertices.card + edgeSum K.edges + _ + _ ≤ 6*H.vertices.card + edgeSum H.edges + _
  omega

/-- A local select/forbid reduction with the exact potential charge for each
surviving edge. Repeated images could only help; linearity makes the accounting
exact on the allowed edge sizes. -/
theorem forbidden {H : Hypergraph V} (failure : MinimalFailure H) (lin : Linear H)
    (X Y : Finset V) (sub : X∪Y ⊆ H.vertices) (used : (X∪Y).Nonempty)
    (r : Room H X Y) {allowance : ℕ}
    (correction : 2*b0 (reduced H X Y r) + b1 (reduced H X Y r) ≤ allowance)
    (paid : 24*X.card + allowance + ∑ e ∈ (H.delete X).edges, damage Y e ≤
      6*(X∪Y).card + edgeSum (lost H X)) : False := by
  obtain ⟨adm,smaller,lift,saved⟩ := reduction_stats failure.admissible lin X Y sub used r
  have impossible := failure.insufficient adm smaller lift
  unfold phi at impossible
  omega

theorem zero_of_long {H : Hypergraph V} (lin : Linear H) {X Y : Finset V} (r : Room H X Y)
    (long : ∀ e ∈ (H.delete X).edges, 3 ≤ (e \ Y).card) :
    2*b0 (reduced H X Y r) + b1 (reduced H X Y r) ≤ 0 := by
  apply le_of_eq
  apply no_correction_of_long (linear_reduce lin X Y r.can)
  intro d hd
  obtain ⟨e,he,rfl⟩ := mem_image.mp hd
  exact long e he

theorem lost_single (H : Hypergraph V) (x : V) : lost H {x} = H.pencil x := by
  ext e
  simp [lost,Hypergraph.delete,Hypergraph.pencil,disjoint_singleton_right]
  tauto

end SparseTuran.HY.Terminal
