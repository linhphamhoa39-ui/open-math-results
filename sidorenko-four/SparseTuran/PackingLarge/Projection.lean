import SparseTuran.PackingLarge.Shapes
import SparseTuran.Matching.Models
import Mathlib.Tactic.FinCases

namespace SparseTuran.PackingLarge

open Finset
variable {V : Type*} [DecidableEq V]

def indices (x : BitVec w) : Finset (Fin w) := univ.filter (fun i => x.getLsbD i)

def verts (f : Fin w ↪ V) (x : BitVec w) : Finset V := (indices x).map f

def ambient (f : Fin w ↪ V) : Finset V := univ.map f

def encode (f : Fin w ↪ V) (s : Finset V) : BitVec w :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => decide (f i ∈ s)))).cast (by simp)

@[simp] theorem bit_encode (f : Fin w ↪ V) (s : Finset V) (i : Fin w) :
    (encode f s).getLsbD i = decide (f i ∈ s) := by
  simp only [encode, BitVec.getLsbD_cast, BitVec.getLsb_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some]

@[simp] theorem mem_verts (f : Fin w ↪ V) (x : BitVec w) (v : V) :
    v ∈ verts f x ↔ ∃ i : Fin w, x.getLsbD i = true ∧ f i = v := by
  simp [verts,indices]

@[simp] theorem mem_ambient (f : Fin w ↪ V) (v : V) :
    v ∈ ambient f ↔ ∃ i, f i = v := by simp [ambient]

theorem verts_encode (f : Fin w ↪ V) (s : Finset V) :
    verts f (encode f s) = s ∩ ambient f := by
  ext v
  simp only [mem_verts,bit_encode,decide_eq_true_eq,mem_inter,mem_ambient]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨h,i,rfl⟩
  · rintro ⟨h,i,rfl⟩
    exact ⟨i,h,rfl⟩

theorem verts_and (f : Fin w ↪ V) (x y : BitVec w) :
    verts f (x &&& y) = verts f x ∩ verts f y := by
  ext v
  simp only [mem_verts,BitVec.getLsbD_and,Bool.and_eq_true,mem_inter]
  constructor
  · rintro ⟨i,⟨a,b⟩,rfl⟩
    exact ⟨⟨i,a,rfl⟩,i,b,rfl⟩
  · rintro ⟨⟨i,a,rfl⟩,j,b,h⟩
    obtain rfl := f.injective h
    exact ⟨_,⟨a,b⟩,rfl⟩

theorem verts_nonempty (f : Fin w ↪ V) (x : BitVec w) :
    (verts f x).Nonempty ↔ x ≠ 0 := by
  constructor
  · rintro ⟨v,h⟩ rfl
    simpa using h
  · intro h
    by_contra hn
    apply h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases hb : x.getLsbD i
    · simp
    · exact False.elim (hn ⟨f ⟨i,hi⟩,(mem_verts _ _ _).2 ⟨⟨i,hi⟩,hb,rfl⟩⟩)

theorem mask_hits (f : Fin w ↪ V) (x y : BitVec w) :
    x &&& y ≠ 0 ↔ ∃ v ∈ verts f x, v ∈ verts f y := by
  rw [← verts_nonempty f,verts_and]
  simp only [Finset.Nonempty, mem_inter]

set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem weight_six : ∀ x : BitVec 6, (indices x).card = (wt x 6).toNat := by decide
private theorem weight_nine : ∀ x : BitVec 9, (indices x).card = (wt x 9).toNat := by decide

theorem card_verts {w : Nat} (hw : w = 6 ∨ w = 9) (f : Fin w ↪ V) (x : BitVec w) :
    (verts f x).card = (wt x w).toNat := by
  rw [verts,card_map]
  rcases hw with rfl|rfl
  · exact weight_six x
  · exact weight_nine x

end SparseTuran.PackingLarge
