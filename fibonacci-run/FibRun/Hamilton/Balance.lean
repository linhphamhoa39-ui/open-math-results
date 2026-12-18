import FibRun.Hamilton.Schedule
import FibRun.Hamilton.Wiring

namespace FibRun.Hamilton.Schedule
open Splice Wiring

private def endpoints {α : Type*} (cs : List (α×α)) := cs.flatMap (fun p=>[p.1,p.2])

private theorem mass_eq_sum {α : Type*} (f : α → ℕ) (cs : List (α×α)) :
    mass f cs=((endpoints cs).map f).sum := by
  induction cs with
  | nil => rfl
  | cons p cs ih =>
    cases p
    simp only [endpoints,List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,
      List.sum_cons,mass,add_assoc]
    exact congrArg (_+·) (congrArg (_+·) ih)

private theorem of_perm (d : Layout Port) (h :
    (endpoints (d.front.cuts++d.middle.cuts)).Perm
      (endpoints (d.aPrefix.cuts++d.aSuffix.cuts++d.bSuffix.cuts))) : Balanced d := by
  intro f
  have e := (h.map f).sum_eq
  simp only [←mass_eq_sum,mass_append] at e
  exact e

/-- Each surgery port has the same multiplicity in chronological and spatial
order, including tags sharing a word with a neighboring tag. -/
theorem balanced : ∀ q, Balanced (diagram q)
  | 0 => of_perm _ (by decide)
  | 1 => of_perm _ (by decide)
  | 2 => of_perm _ (by decide)
  | 3 => of_perm _ (by decide)
  | q+4 => by
    intro f
    have old := balanced q f
    simp only [diagram,grow,extend,Strip.cuts,Turn.pos,Turn.neg,turn,mass_append,mass]
    omega

end FibRun.Hamilton.Schedule
