import FibRun.Hamilton.Bits
import FibRun.Hamilton.Coverage
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

namespace FibRun.Hamilton
open RunCount

/-- A graph vertex is a valid visible word in the original dimension. -/
abbrev Host (n : ℕ) := ↥(hosts n)
abbrev Label (n : ℕ) := {x : ℤ // x ∈ Z (n+2)}

noncomputable instance (n : ℕ) : Fintype (Label n) :=
  Fintype.ofEquiv ↥((Z (n+2)).toFinset)
    (Equiv.subtypeEquivRight (fun _ => List.mem_toFinset))

private theorem adj_sym {x y : List Bool} (h : AdjIn x y) : AdjIn y x := by
  induction h with
  | head b w => cases b <;> exact AdjIn.head _ _
  | tail b _ ih => exact .tail _ ih

def hostGraph (n : ℕ) : SimpleGraph (Host n) where
  Adj u v := AdjIn u.val v.val
  symm _ _ h := adj_sym h
  loopless u h := by
    have he := (adjIn_iff_one (u:=u.val) rfl).mp h
    have hz := (mismatch_zero (u:=u.val) rfl).mpr rfl
    omega

theorem host_adj_iff {n : ℕ} {u v : Host n} :
    (hostGraph n).Adj u v ↔ mismatches u.val v.val=1 :=
  adjIn_iff_one ((IrregularSeries.host_iff.mp u.property).1.trans
    (IrregularSeries.host_iff.mp v.property).1.symm)

def labelGraph (n : ℕ) : SimpleGraph (Label n) where
  Adj u v := BitEdge u.val v.val
  symm _ _ h := bitEdge_symm h
  loopless _ := by rintro ⟨k,h⟩; rw [Nat.xor_self] at h; exact (Nat.two_pow_pos k).ne h

def encodeHost {n : ℕ} (w : Host n) : Label n :=
  ⟨little w.val,mem_Z.mpr (legal_iff_host.mpr ⟨w.val,w.property,rfl⟩)⟩

theorem encodeHost_bijective (n : ℕ) : Function.Bijective (@encodeHost n) := by
  constructor
  · intro u v e
    apply Subtype.ext
    apply little_injective ((IrregularSeries.host_iff.mp u.property).1.trans
      (IrregularSeries.host_iff.mp v.property).1.symm)
    have ee : (little u.val : ℤ)=(little v.val : ℤ) := congrArg Subtype.val e
    exact_mod_cast ee
  · intro x
    obtain ⟨w,hw,h⟩ := legal_iff_host.mp (mem_Z.mp x.property)
    exact ⟨⟨w,hw⟩,Subtype.ext h⟩

noncomputable def hostIso (n : ℕ) : hostGraph n ≃g labelGraph n where
  toEquiv := Equiv.ofBijective encodeHost (encodeHost_bijective n)
  map_rel_iff' := by
    intro u v
    exact bitEdge_iff_adjIn ((IrregularSeries.host_iff.mp u.property).1.trans
      (IrregularSeries.host_iff.mp v.property).1.symm)

theorem host_card (n : ℕ) : Fintype.card (Host n) = (Z (n+2)).length := by
  classical
  rw [Fintype.card_congr (hostIso n).toEquiv]
  let eqv : ↥((Z (n+2)).toFinset) ≃ Label n := Equiv.subtypeEquivRight (fun _ => List.mem_toFinset)
  rw [←Fintype.card_congr eqv,Fintype.card_coe,List.toFinset_card_of_nodup (nodup_Z _)]

theorem host_of_label {n : ℕ} (h : (labelGraph n).IsHamiltonian) : (hostGraph n).IsHamiltonian := by
  intro hc
  have hcard := Fintype.card_congr (hostIso n).toEquiv
  obtain ⟨v,w,hw⟩ := h (by omega)
  let f := (hostIso n).symm
  exact ⟨f v,w.map f.toHom,hw.map f.toHom f.bijective⟩

end FibRun.Hamilton
