import FibRun.Hamilton.Wiring
import FibRun.Hamilton.Incidence

namespace FibRun.Hamilton.Patch
open Wiring Splice

variable {α β : Type*}

/-- The final vertex of a nonempty path represented by a head and a tail. -/
def terminal (a : α) : List α → α
  | [] => a
  | b::xs => terminal b xs

theorem terminal_last (a : α) (xs : List α) : (a::xs).getLast?=some (terminal a xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => exact (List.getLast?_cons_cons ..).trans (ih b)

def oldEdges (a : α) : List α → List (α × α)
  | [] => []
  | b::xs => (a,b)::oldEdges b xs

theorem oldEdges_zip (a : α) (xs : List α) : oldEdges a xs=(a::xs).zip xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => simp [oldEdges,ih,List.zip]

/-- Make one keep/remove choice for each edge, preserving the original order in both lists. -/
inductive Split : α → List α → List (α × α) → List (α × α) → Prop where
  | nil (a : α) : Split a [] [] []
  | keep {a b xs cs ks} : Split b xs cs ks → Split a (b::xs) cs ((a,b)::ks)
  | cut {a b xs cs ks} : Split b xs cs ks → Split a (b::xs) ((a,b)::cs) ks

theorem find_split (a : α) (xs : List α) (cs : List (α × α))
    (hs : cs.Sublist (oldEdges a xs)) : ∃ ks, Split a xs cs ks := by
  induction xs generalizing a cs with
  | nil =>
    have h : cs=[] := by simpa [oldEdges] using hs
    subst cs; exact ⟨[],.nil _⟩
  | cons b xs ih =>
    change cs.Sublist ((a,b)::oldEdges b xs) at hs
    cases hs with
    | cons _ h => obtain ⟨ks,hk⟩ := ih _ _ h; exact ⟨_,.keep hk⟩
    | cons₂ _ h => obtain ⟨ks,hk⟩ := ih _ _ h; exact ⟨_,.cut hk⟩

namespace Split

variable {a : α} {xs : List α} {cs ks : List (α×α)}

theorem masses (s : Split a xs cs ks) (f : α → ℕ) :
    mass f cs + mass f ks = mass f (oldEdges a xs) := by
  induction s with
  | nil => rfl
  | keep h ih => simp only [oldEdges,mass]; omega
  | cut h ih => simp only [oldEdges,mass]; omega

theorem spans_mono (s : Split a xs cs ks) (f : α → Bool) (h : mono f ks) :
    mono f (spans a cs (terminal a xs)) := by
  induction s with
  | nil => simp [spans,linksFrom,finish,terminal,mono]
  | @keep a b ys cs ks hh ih =>
    obtain ⟨hab,hk⟩ := (mono_cons _ _ _ _).mp h
    have hu := ih hk
    cases cs with
    | nil => simpa [spans,linksFrom,finish,terminal,mono,hab] using hu
    | cons p ps =>
      obtain ⟨u,v⟩ := p
      simpa [spans,linksFrom,finish,terminal,mono_cons,hab] using hu
  | cut hh ih => simpa [spans,linksFrom,finish,terminal] using ih h

theorem keeps_edges {R : α → α → Prop} (s : Split a xs cs ks) (hc : (a::xs).Chain' R) :
    ∀ p∈ks, R p.1 p.2 := by
  induction s with
  | nil => simp
  | keep hh ih => simpa using And.intro (List.chain'_cons.mp hc).1 (ih (List.chain'_cons.mp hc).2)
  | cut hh ih => exact ih (List.chain'_cons.mp hc).2

theorem restore_mono (s : Split a xs cs ks) (f : α → Bool) (hk : mono f ks)
    (hc : mono f cs) : mono f (oldEdges a xs) := by
  induction s with
  | nil => exact hk
  | keep hh ih => exact (mono_cons _ _ _ _).mpr ⟨((mono_cons _ _ _ _).mp hk).1,ih ((mono_cons _ _ _ _).mp hk).2 hc⟩
  | cut hh ih => exact (mono_cons _ _ _ _).mpr ⟨((mono_cons _ _ _ _).mp hc).1,ih hk ((mono_cons _ _ _ _).mp hc).2⟩

end Split

theorem path_color (a : α) (xs : List α) (f : α → Bool) (h : mono f (oldEdges a xs)) :
    ∀ v∈a::xs, f v=f a := by
  induction xs generalizing a with
  | nil => simp
  | cons b xs ih =>
    have hh := (mono_cons _ _ _ _).mp h
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · rfl
    · exact (ih b hh.2 v hv).trans hh.1.symm

theorem path_mass (a : α) (xs : List α) (f : α → ℕ) :
    mass f (oldEdges a xs) + f a + f (terminal a xs) = 2*((a::xs).map f).sum := by
  induction xs generalizing a with
  | nil => simp [oldEdges,terminal,mass]; omega
  | cons b xs ih => simp only [List.map_cons,List.sum_cons,terminal,oldEdges,mass] at *; have := ih b; omega

theorem mono_map (v : α → β) (c : β → Bool) (es : List (α×α)) :
    mono c (es.map (Prod.map v v)) ↔ mono (c∘v) es := by
  constructor
  · intro h p hp; exact h _ (List.mem_map_of_mem hp)
  · intro h p hp; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp; exact h q hq

theorem spans_map (v : α → β) (a b : α) (cs : List (α × α)) :
    (spans a cs b).map (Prod.map v v)=spans (v a) (cs.map (Prod.map v v)) (v b) := by
  induction cs generalizing a with
  | nil => rfl
  | cons p cs ih => cases p; simp only [spans,linksFrom,finish,List.map_cons,List.cons_append,
      Prod.map_apply]; exact congrArg (_::·) (ih _)

theorem mono_of_all (c : α → Bool) (d : Bool) (s : Strip α) (h : s.all (fun x => c x=d)) :
    mono c s.cuts := by
  induction s with
  | cut p e => simp [Strip.cuts,mono,h.1,h.2]
  | append a b ha hb => exact (mono_append _ _ _).mpr ⟨ha h.1,hb h.2⟩

end FibRun.Hamilton.Patch
