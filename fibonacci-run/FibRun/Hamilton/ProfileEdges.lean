import FibRun.Hamilton.Profile

namespace FibRun.Hamilton.LowProfile

def originalEdges (xs : List ℤ) := xs.zip xs.tail

def edgeList : Summary → List (ℤ × ℤ) | none => [] | some s => s.edges

def start : Summary → Option ℤ | none => none | some s => s.first

theorem trace_cons_start (f : ℤ → Option ℤ) (a : ℤ) (xs : List ℤ) :
    start (trace f (a::xs))=f a := by
  simp only [trace]
  cases trace f xs <;> rfl

private theorem trace_cons_some (f : ℤ → Option ℤ) (a : ℤ) (xs : List ℤ) :
    ∃ s,trace f (a::xs)=some s := by
  simp only [trace]
  cases trace f xs <;> exact ⟨_,rfl⟩

theorem edges_cons_cons (f : ℤ → Option ℤ) (a b : ℤ) (xs : List ℤ) :
    edgeList (trace f (a::b::xs))=pair (f a) (f b)++edgeList (trace f (b::xs)) := by
  obtain ⟨s,h⟩ := trace_cons_some f b xs
  have hs := trace_cons_start f b xs
  rw [h] at hs
  change s.first=f b at hs
  change edgeList (join (singleton (f a)) (trace f (b::xs)))=_
  rw [h,←hs]
  rfl

theorem kept_edges (xs : List ℤ) : (edgeList (profile xs)).Sublist (originalEdges xs) := by
  induction xs with
  | nil => exact .slnil
  | cons a xs ih =>
    cases xs with
    | nil => exact .slnil
    | cons b xs =>
      change (edgeList (trace cutoff (a::b::xs))).Sublist ((a,b)::originalEdges (b::xs))
      rw [edges_cons_cons]
      by_cases ha : 0≤a ∧ a≤73 <;> by_cases hb : 0≤b ∧ b≤73
      · simpa [cutoff,ha,hb,pair] using ih.cons₂ (a,b)
      all_goals simpa [cutoff,ha,hb,pair] using ih.cons (a,b)

theorem join_star_of_dull {s : Summary} (h : s=none ∨ s=star) :
    join s star=star ∧ join star s=star := by rcases h with rfl|rfl <;> decide

@[simp] theorem backwards_star : backwards star=star := rfl

end FibRun.Hamilton.LowProfile
