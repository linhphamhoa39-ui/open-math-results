import SparseTuran.Operations
import SparseTuran.Greedy
import SparseTuran.HY.Correction

namespace SparseTuran
open Finset Hypergraph
variable {V : Type*} [DecidableEq V]

namespace HY

/-- The statement of the mixed transversal inequality, parameterized by the
ambient label type so reductions can use their original labels. -/
def MixedBound (V : Type*) [DecidableEq V] : Prop :=
  ∀ J : Hypergraph V, J.Subcubic → (∀ e ∈ J.edges, 2 ≤ e.card ∧ e.card ≤ 4) → 24*J.τ ≤ phi J

omit [DecidableEq V] in
theorem room_four {H : Hypergraph V} (u : Uniform H.edges 4) (e : Finset V) (he : e ∈ H.edges) :
    2 ≤ e.card := by rw [u e he]; decide

theorem subcubic_shrink {H : Hypergraph V} (x : V) (u : Uniform H.edges 4) (sub : H.Subcubic) :
    (H.shrink x (room_four u)).Subcubic :=
  fun z hz => (H.degree_shrink_le _ _ _).trans (sub z (mem_erase.mp hz).2)

theorem ranks_shrink {H : Hypergraph V} (x : V) (u : Uniform H.edges 4) :
    ∀ e ∈ (H.shrink x (room_four u)).edges, e.card = 3 ∨ e.card = 4 := by
  rintro f hf
  obtain ⟨e, he, rfl⟩ := mem_image.mp hf
  rw [card_erase_eq_ite,u e he]
  split_ifs <;> decide

theorem pairs_shrink {H : Hypergraph V} (x : V) (u : Uniform H.edges 4) :
    Short (H.shrink x (room_four u)) 2 = ∅ := by
  apply eq_empty_of_forall_not_mem
  intro f hf
  obtain ⟨hf,hsize⟩ := mem_filter.mp hf
  have := ranks_shrink x u f hf
  omega

theorem triples_shrink {H : Hypergraph V} (x : V) (u : Uniform H.edges 4) :
    Short (H.shrink x (room_four u)) 3 = (H.pencil x).image (·.erase x) := by
  ext f
  constructor
  · intro hf
    obtain ⟨hf,hsize⟩ := mem_filter.mp hf
    obtain ⟨e,he,rfl⟩ := mem_image.mp hf
    apply mem_image_of_mem
    refine mem_filter.mpr ⟨he,?_⟩
    by_contra hx
    have h4 := u e he
    rw [erase_eq_of_not_mem hx,h4] at hsize
    contradiction
  · intro hf
    obtain ⟨e,he,rfl⟩ := mem_image.mp hf
    obtain ⟨he,hx⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_image_of_mem _ he,by have := card_erase_add_one hx; have := u e he; omega⟩

theorem triple_count_shrink {H : Hypergraph V} (x : V) (u : Uniform H.edges 4) :
    (Short (H.shrink x (room_four u)) 3).card = H.degree x := by
  rw [triples_shrink x u,card_image_of_injOn]
  · rfl
  · exact (erase_injOn u x).mono (fun _ he => (mem_filter.mp he).1)

omit [DecidableEq V] in
theorem weight_four {H : Hypergraph V} (u : Uniform H.edges 4) :
    weight H = 6*H.vertices.card + 4*H.edges.card := by
  simp only [weight]
  have : (∑ e ∈ H.edges, edgeWeight e.card) = ∑ _e ∈ H.edges, 4 :=
    sum_congr rfl (fun e he => by rw [u e he]; rfl)
  rw [this]
  simp [Nat.mul_comm]

theorem weight_shrink {H : Hypergraph V} {x : V} (hx : x ∈ H.vertices) (u : Uniform H.edges 4) :
    weight (H.shrink x (room_four u)) + 6 = weight H + 2 * H.degree x := by
  rw [weight_four u]
  unfold weight
  change 6*(H.vertices.erase x).card +
    (∑ e ∈ H.edges.image (·.erase x), edgeWeight e.card) + 6 = _
  rw [sum_image (erase_injOn u x)]
  have hterm : ∀ e ∈ H.edges, edgeWeight (e.erase x).card = 4 + (if x ∈ e then 2 else 0) := by
    intro e he
    rw [card_erase_eq_ite,u e he]
    by_cases h : x ∈ e <;> simp [h,edgeWeight]
  rw [sum_congr rfl hterm,sum_add_distrib]
  have hc := card_erase_add_one hx
  simp [degree,pencil,← sum_filter] at *
  omega

theorem subcubic_four_bound (bh : MixedBound V) {H : Hypergraph V} (u : Uniform H.edges 4)
    (sub : H.Subcubic) : 12*H.τ ≤ 3*H.vertices.card+2*H.edges.card := by
  have nil (k : ℕ) (ne : k ≠ 4) : Short H k = ∅ := by
    apply eq_empty_of_forall_not_mem
    intro e he
    obtain ⟨he,hk⟩ := mem_filter.mp he
    exact ne (hk.symm.trans (u e he))
  obtain ⟨b0,b1⟩ := no_corrections_of_few_triples (nil 2 (by decide))
    (show (Short H 3).card ≤ 1 by simp [nil 3 (by decide)])
  have main := bh H sub (fun e he => by rw [u e he]; decide)
  rw [phi,b0,b1,weight_four u] at main
  omega

theorem leaf_bound (bh : MixedBound V) {H : Hypergraph V} (u : Uniform H.edges 4)
    (sub : H.Subcubic) {x : V} (hx : x ∈ H.vertices) (hd : H.degree x = 1) :
    24*H.τ + 4 ≤ 6*H.vertices.card+4*H.edges.card := by
  let J := H.shrink x (room_four u)
  have trip : (Short J 3).card ≤ 1 := by rw [triple_count_shrink x u,hd]
  obtain ⟨b0,b1⟩ := no_corrections_of_few_triples (pairs_shrink x u) trip
  have main := bh J (subcubic_shrink x u sub) (fun e he => by have := ranks_shrink x u e he; omega)
  rw [phi,b0,b1] at main
  have w := weight_shrink hx u
  rw [weight_four u,hd] at w
  have ht : H.τ ≤ J.τ := H.tau_shrink x _
  change weight J + _ = _ at w
  omega

/-- The two shrunk edges must be contained in an isolated member of the bad
family when a degree-two vertex occurs at equality. -/
theorem isolated_block (bh : MixedBound V) {H : Hypergraph V} (u : Uniform H.edges 4)
    (sub : H.Subcubic) (eq : 12*H.τ = 3*H.vertices.card+2*H.edges.card)
    {x : V} (hx : x ∈ H.vertices) (hd : H.degree x = 2) :
    (blocks (H.shrink x (room_four u)) 0).Nonempty := by
  let J := H.shrink x (room_four u)
  have trip : (Short J 3).card ≤ 2 := by rw [triple_count_shrink x u,hd]
  have b1 : HY.b1 J ≤ 1 := b1_le_one_of_two_triples (pairs_shrink x u) trip
  have main := bh J (subcubic_shrink x u sub) (fun e he => by have := ranks_shrink x u e he; omega)
  rw [phi] at main
  have w := weight_shrink hx u
  rw [weight_four u,hd] at w
  have ht : H.τ ≤ J.τ := H.tau_shrink x _
  change weight J + _ = _ at w
  apply card_pos.mp
  change 0 < b0 J
  omega

end HY
end SparseTuran
