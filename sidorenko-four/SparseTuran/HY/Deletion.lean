import SparseTuran.HY.BadConnected
import SparseTuran.HY.BadCritical

namespace SparseTuran.HY

open Finset
variable {V : Type*} [DecidableEq V]

/-- An embedded copy uses its actual edge set, including every vertex of the copy. -/
def Embedded (H : Hypergraph V) (F : Family V) : Prop := F ⊆ H.edges ∧
  ∃ B : Hypergraph V, Bad B ∧ B.edges = F ∧ B.vertices = support F

noncomputable def candidates (H : Hypergraph V) : Finset (Family V) := by
  classical exact H.edges.powerset.filter (Embedded H)

lemma mem_candidates {H : Hypergraph V} {F : Family V} : F ∈ candidates H ↔ Embedded H F := by
  classical
  simp only [candidates,mem_filter,mem_powerset]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

def Apart (M : Finset (Family V)) : Prop :=
  ∀ F ∈ M, ∀ G ∈ M, F ≠ G → Disjoint (support F) (support G)

noncomputable def collections (H : Hypergraph V) : Finset (Finset (Family V)) := by
  classical exact (candidates H).powerset.filter Apart

lemma mem_collections {H : Hypergraph V} {M : Finset (Family V)} : M ∈ collections H ↔
    M ⊆ candidates H ∧ Apart M := by classical simp [collections]

def credit (H : Hypergraph V) (F : Family V) : ℕ := 2 - (boundary H F).card

noncomputable def weightedCorrection (H : Hypergraph V) : ℕ :=
  (collections H).sup fun M => ∑ F ∈ M, credit H F

lemma touching_count {M : Finset (Family V)} (apart : Apart M) (f : Finset V) :
    (M.filter (fun F => ¬Disjoint f (support F))).card ≤ f.card := by
  classical
  let A := M.filter (fun F => ¬Disjoint f (support F))
  have hit (a : A) : ∃ x ∈ f, x ∈ support a.val :=
    not_disjoint_iff.mp (mem_filter.mp a.property).2
  let p (a : A) : f := ⟨(hit a).choose,(hit a).choose_spec.1⟩
  apply card_le_card_of_injective (f:=p)
  intro a b eq
  apply Subtype.ext
  by_contra ne
  have hd := apart a.val (mem_filter.mp a.property).1 b.val (mem_filter.mp b.property).1 ne
  have pe : (p a).val = (p b).val := congrArg Subtype.val eq
  change (hit a).choose = (hit b).choose at pe
  exact disjoint_left.mp hd (hit a).choose_spec.2 (pe ▸ (hit b).choose_spec.2)

private lemma credit_delete {H K : Hypergraph V} {f : Finset V} (hk : K.edges = H.edges.erase f)
    (F : Family V) : credit K F ≤ credit H F + if Disjoint f (support F) then 0 else 1 := by
  have boundaryLe : boundary H F ⊆ insert f (boundary K F) := by
    intro e he
    obtain ⟨eh,ne⟩ := mem_filter.mp he
    obtain ⟨hm,ef⟩ := mem_sdiff.mp eh
    by_cases eq : e = f
    · simp [eq]
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hk ▸ mem_erase.mpr ⟨eq,hm⟩,ef⟩,ne⟩)
  by_cases hd : Disjoint f (support F)
  · have hsub : boundary H F ⊆ boundary K F := by
      intro e he
      rcases mem_insert.mp (boundaryLe he) with eq|hm
      · exact ((mem_filter.mp he).2 (eq ▸ hd)).elim
      · exact hm
    have hc := card_le_card hsub
    simp [hd,credit]; omega
  · have hc := (card_le_card boundaryLe).trans (card_insert_le ..)
    simp [hd,credit]; omega

/-- Deleting a single edge can raise the best weighted packing by at most its size. -/
theorem weightedCorrection_delete {H K : Hypergraph V} {f : Finset V}
    (hk : K.edges = H.edges.erase f) : weightedCorrection K ≤ weightedCorrection H + f.card := by
  classical
  apply Finset.sup_le
  intro M hM
  obtain ⟨hsub,apart⟩ := mem_collections.mp hM
  have hM' : M ∈ collections H := mem_collections.mpr ⟨fun F hF => by
    obtain ⟨hm,hb⟩ := mem_candidates.mp (hsub hF)
    rw [hk] at hm
    exact mem_candidates.mpr ⟨hm.trans (erase_subset ..),hb⟩,apart⟩
  have best : ∑ F ∈ M, credit H F ≤ weightedCorrection H :=
    Finset.le_sup (f:=fun M => ∑ F ∈ M, credit H F) hM'
  have inc := touching_count apart f
  calc ∑ F ∈ M, credit K F ≤ ∑ F ∈ M, (credit H F + if Disjoint f (support F) then 0 else 1) :=
        sum_le_sum fun F _ => credit_delete hk F
    _ = (∑ F ∈ M, credit H F) + (M.filter (fun F => ¬Disjoint f (support F))).card := by
      rw [sum_add_distrib,Finset.card_filter]
      simp only [ite_not]
    _ ≤ _ := Nat.add_le_add best inc

end SparseTuran.HY
