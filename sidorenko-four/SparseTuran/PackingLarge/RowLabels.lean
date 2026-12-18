import SparseTuran.PackingLarge.Projection
import Mathlib.Data.Fintype.EquivFin

namespace SparseTuran.PackingLarge

open Finset
variable {V : Type*} [DecidableEq V]

def Four.entry (x : Four α) : Fin 4 → α := ![x.a,x.b,x.c,x.d]

theorem Four.ext_entry {x y : Four α} (h : ∀ i, x.entry i = y.entry i) : x = y := by
  cases x
  cases y
  simp only [Four.mk.injEq]
  exact ⟨h 0,h 1,h 2,h 3⟩

def fromRows (p : Fin 4 → α) : Four α := ⟨p 0,p 1,p 2,p 3⟩

@[simp] theorem entry_fromRows (p : Fin 4 → α) (i : Fin 4) : (fromRows p).entry i = p i := by
  fin_cases i <;> rfl

@[simp] theorem entry_map (x : Four α) (f : α → β) (i : Fin 4) :
    (x.map f).entry i = f (x.entry i) := by fin_cases i <;> rfl

@[simp] theorem entry_zip (x : Four α) (y : Four β) (f : α → β → γ) (i : Fin 4) :
    (x.zip f y).entry i = f (x.entry i) (y.entry i) := by fin_cases i <;> rfl

def project (f : Fin w ↪ V) (rows : Fin 4 → Finset V) : Four (BitVec w) :=
  fromRows (fun i => encode f (rows i))

def demandFor (rows : Fin 4 → Finset V) (T : Finset V) (s : Demand) : Prop :=
  ∀ i : Fin 4, s.getLsbD i = true → ∃ u ∈ rows i, u ∈ T

theorem needed_entry (x : Four (BitVec w)) (t : BitVec w) (i : Fin 4) :
    (needed t x).getLsbD i = decide (t &&& x.entry i = 0) := by
  fin_cases i <;> simp only [needed,BitVec.getLsbD_or,Four.entry]
  all_goals split <;> split <;> split <;> split <;> simp_all

theorem projected_meets (rows : Fin 4 → Finset V) (f : Fin w ↪ V) (t : BitVec w) (i : Fin 4) :
    (needed t (project f rows)).getLsbD i = false ↔ ∃ u ∈ rows i, u ∈ verts f t := by
  rw [needed_entry,project,entry_fromRows,decide_eq_false_iff_not]
  change (t &&& encode f (rows i) ≠ 0) ↔ _
  rw [mask_hits f t (encode f (rows i)),verts_encode]
  constructor
  · rintro ⟨u,hu,ru⟩
    exact ⟨u,(mem_inter.mp ru).1,hu⟩
  · rintro ⟨u,ru,hu⟩
    obtain ⟨j,_,rfl⟩ := (mem_verts _ _ _).1 hu
    exact ⟨_,hu,mem_inter.mpr ⟨ru,(mem_ambient _ _).2 ⟨j,rfl⟩⟩⟩

theorem hits_project (rows : Fin 4 → Finset V) (f : Fin w ↪ V) (t : BitVec w)
    {s : Demand} (h : hits s (project f rows) t = true) : demandFor rows (verts f t) s := by
  intro i hi
  apply (projected_meets _ _ _ _).1
  have hz := congrArg (fun v : Demand => v.getLsbD i) (of_decide_eq_true h)
  have hz0 : (0 : Demand).getLsbD i = false := by fin_cases i <;> decide
  simpa only [BitVec.getLsbD_and,hi,Bool.and_true] using hz.trans hz0

end SparseTuran.PackingLarge
