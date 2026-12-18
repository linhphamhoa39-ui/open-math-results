import Mathlib.Data.List.Basic
import Mathlib.Data.Int.Basic

namespace FibRun.Hamilton
namespace LowProfile

/-- Information about a nonempty word list visible at labels accepted by a test. -/
structure Visible where
  first : Option ℤ
  last : Option ℤ
  values : List ℤ
  edges : List (ℤ × ℤ)
  deriving DecidableEq, Repr

abbrev Summary := Option Visible

def pair : Option ℤ → Option ℤ → List (ℤ × ℤ)
  | some a,some b => [(a,b)]
  | _,_ => []

def join : Summary → Summary → Summary
  | none,b => b
  | a,none => a
  | some a,some b => some ⟨a.first,b.last,a.values++b.values,
      a.edges++pair a.last b.first++b.edges⟩

@[simp] theorem join_none (x : Summary) : join x none=x := by cases x <;> rfl
@[simp] theorem none_join (x : Summary) : join none x=x := by cases x <;> rfl

theorem join_assoc (a b c : Summary) : join (join a b) c=join a (join b c) := by
  cases a <;> cases b <;> cases c <;> simp [join,List.append_assoc]

def singleton (x : Option ℤ) : Summary := some ⟨x,x,x.toList,[]⟩

def trace (f : ℤ → Option ℤ) : List ℤ → Summary
  | [] => none
  | x::xs => join (singleton (f x)) (trace f xs)

@[simp] theorem trace_nil (f : ℤ → Option ℤ) : trace f []=none := rfl

theorem trace_append (f : ℤ → Option ℤ) (xs ys : List ℤ) :
    trace f (xs++ys)=join (trace f xs) (trace f ys) := by
  induction xs with
  | nil => simp [trace]
  | cons x xs ih => simp only [List.cons_append,trace,ih,join_assoc]

def backwards : Summary → Summary
  | none => none
  | some a => some ⟨a.last,a.first,a.values.reverse,a.edges.reverse.map Prod.swap⟩

private theorem pair_reverse (a b : Option ℤ) : ((pair a b).map Prod.swap).reverse=pair b a := by
  cases a <;> cases b <;> rfl

theorem backwards_join (a b : Summary) : backwards (join a b)=join (backwards b) (backwards a) := by
  cases a <;> cases b <;> simp [backwards,join,List.reverse_append,pair_reverse,List.append_assoc]

theorem trace_reverse (f : ℤ → Option ℤ) (xs : List ℤ) : trace f xs.reverse=backwards (trace f xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons,trace_append,ih]
    change join (backwards (trace f xs)) (join (singleton (f x)) none)=
      backwards (join (singleton (f x)) (trace f xs))
    rw [backwards_join,join_none]
    cases f x <;> rfl

def star : Summary := singleton none

@[simp] theorem join_star : join star star=star := rfl

theorem trace_high (f : ℤ → Option ℤ) {xs : List ℤ} (hne : xs≠[]) (h : ∀ w∈xs,f w=none) :
    trace f xs=star := by
  induction xs with
  | nil => exact (hne rfl).elim
  | cons a as ih =>
    have ha := h a (by simp)
    cases as with
    | nil => simp [trace,ha,singleton,join,star]
    | cons b bs =>
      rw [trace,ha,ih (by simp) (fun w hw => h w (List.mem_cons_of_mem _ hw))]
      rfl

def cutoff (v : ℤ) : Option ℤ := if 0≤v ∧ v≤73 then some v else none

def profile := trace cutoff

def cat (xs : List Summary) : Summary := xs.foldr join none


theorem cat_append (xs ys : List Summary) : cat (xs++ys)=join (cat xs) (cat ys) := by
  induction xs with
  | nil => simp [cat]
  | cons x xs ih => change join x (cat (xs++ys))=join (join x (cat xs)) (cat ys); rw [ih,join_assoc]

theorem trace_flatten (f : ℤ → Option ℤ) (rows : List (List ℤ)) :
    trace f rows.flatten=cat (rows.map (trace f)) := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    change trace f (a++rows.flatten)=join (trace f a) (cat (rows.map (trace f)))
    rw [trace_append,ih]

theorem cat_star_map {α : Type} (xs : List α) (hne : xs≠[]) :
    cat (xs.map (fun _ => star))=star := by
  induction xs with
  | nil => exact (hne rfl).elim
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b bs =>
      change join star (cat ((b::bs).map (fun _=>star)))=star
      rw [ih (by simp),join_star]

end LowProfile
end FibRun.Hamilton
