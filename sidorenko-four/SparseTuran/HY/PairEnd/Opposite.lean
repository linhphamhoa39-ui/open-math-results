import SparseTuran.HY.PairEnd.Switch
import SparseTuran.HY.Middle.Cut

namespace SparseTuran.HY.PairEnd

open Finset Terminal
variable {V : Type*} [DecidableEq V] {H : Hypergraph V}

/-- Deleting two disjoint pairs costs two selected points. The two crossing
quadruples each save two incidence charges, independent of the other edges. -/
theorem opposite_impossible (fail : MinimalFailure H) {E D a b T : Finset V}
    (hE : E ∈ H.edges) (hD : D ∈ H.edges) (e2 : E.card=2) (d2 : D.card=2) (apart : Disjoint E D)
    (ha : a ∈ H.edges) (hb : b ∈ H.edges) (a4 : a.card=4) (b4 : b.card=4) (ab : a≠b)
    (touch : ∀ e ∈ ({a,b} : Family V), ¬Disjoint e E ∧ ¬Disjoint e D)
    (take : Hits (lost H (E∪D)) T) (small : T.card ≤ 2) : False := by
  classical
  let S := E∪D
  let R : Family V := {E,D}
  let W := lost H S \ R
  have sc : S.card = 4 := by rw [show S=E∪D from rfl,card_union_of_disjoint apart,e2,d2]
  have ed : E ≠ D := fun eq => by have z := disjoint_self.mp (eq ▸ apart : Disjoint D D); simp [z] at d2
  have sub : S ⊆ H.vertices := union_subset (H.contained _ hE) (H.contained _ hD)
  have used : S.Nonempty := card_pos.mp (by omega)
  have removed (e : Finset V) (he : e ∈ H.edges) (no : ¬Disjoint e S) : e ∈ lost H S :=
    mem_sdiff.mpr ⟨he,fun h => no (mem_filter.mp h).2⟩
  have Rsub : R ⊆ lost H S := by
    apply insert_subset_iff.mpr
    have de := card_pos.mp (show 0<E.card by omega)
    have dd := card_pos.mp (show 0<D.card by omega)
    exact ⟨removed E hE (fun dis => (de.ne_empty (disjoint_self.mp (dis.mono_right subset_union_left)))),
      singleton_subset_iff.mpr (removed D hD (fun dis => (dd.ne_empty (disjoint_self.mp
        (dis.mono_right subset_union_right)))))⟩
  have ra (f : Finset V) (hf : f ∈ ({a,b} : Family V)) :
      f ∈ W ∧ (f \ S).card ≤ 2 ∧ edgeWeight f.card=4 := by
    have known : f∈H.edges ∧ f.card=4 := by
      rcases mem_insert.mp hf with rfl|hh
      · exact ⟨ha,a4⟩
      · exact (mem_singleton.mp hh).symm ▸ ⟨hb,b4⟩
    have gone := removed f known.1 (fun dis => (touch f hf).1 (dis.mono_right subset_union_left))
    have neE : f≠E := fun h => by rw [←h] at e2; omega
    have neD : f≠D := fun h => by rw [←h] at d2; omega
    exact ⟨mem_sdiff.mpr ⟨gone,by simp [R,neE,neD]⟩,
      two_slots known.2 apart (touch f hf).1 (touch f hf).2,by simp [edgeWeight,known.2]⟩
  have la := ra a (mem_insert_self ..)
  have lb := ra b (by simp)
  let C : Family V := {a,b}
  have cs : C ⊆ W := fun f hf => (ra f hf).1
  have unionR : W∪R=lost H S := sdiff_union_of_subset Rsub
  have split : edgeSum W + edgeSum R = edgeSum (lost H S) := by
    unfold edgeSum
    rw [←sum_union (show Disjoint W R from disjoint_sdiff.symm),unionR]
  have wc : edgeSum R=20 := by simp [edgeSum,R,ed,e2,d2,edgeWeight]
  have cost := fail.cut_cost S sub used take
  let K := H.delete S
  have edit : K.edges = (H.edges \ (W∪R)) ∪ ∅ := by
    rw [unionR,union_empty]
    ext e
    simp [K,lost,Hypergraph.delete]
  have corr := correction_slots (K:=K) fail W R ∅ edit (by
    intro f hf
    rcases mem_insert.mp hf with rfl|eq
    · exact ⟨hE,e2⟩
    · exact (mem_singleton.mp eq).symm ▸ ⟨hD,d2⟩)
  have sup : support R = S := by simp [R,S,support]
  rw [sup] at corr
  simp only [card_empty,mul_zero,zero_add] at corr
  have cap (e : Finset V) (he : e∈W) : (e \ S).card ≤ edgeWeight e.card := by
    have adm := fail.admissible.edge_size e (mem_sdiff.mp (mem_sdiff.mp he).1).1
    have le := card_le_card (sdiff_subset (t:=S) (s:=e))
    unfold edgeWeight
    split_ifs <;> omega
  have pay := sum_le_sum (s:=W \ C) (fun e he => cap e (mem_sdiff.mp he).1)
  have combine (funct : Finset V → ℕ) : (∑ e∈W \ C, funct e) + ∑ e∈C, funct e =
      ∑ e∈W, funct e := by rw [←sum_union disjoint_sdiff.symm,sdiff_union_of_subset cs]
  have left := combine (fun e => (e \ S).card)
  have right := combine (fun e => edgeWeight e.card)
  have sumC (g : Finset V → ℕ) : (∑ e∈C, g e) = g a + g b := by simp [C,ab]
  rw [sumC] at left right
  change _ + _ = edgeSum W at right
  change 6*S.card + _ < 24*T.card + (2*b0 K+b1 K) at cost
  omega

end SparseTuran.HY.PairEnd
