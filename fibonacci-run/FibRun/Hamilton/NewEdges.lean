import FibRun.Hamilton.WireSweeps
import FibRun.Hamilton.Wiring

namespace FibRun.Hamilton.Schedule

theorem Wire.links {q : ℕ} {ts : List Tag} {a : Port} {y : ℤ} (h : Wire q (word q a) ts y) :
    (∀ z∈Wiring.linksFrom a (ts.map ports), BitEdge (word q z.1) (word q z.2)) ∧
    word q (Wiring.finish a (ts.map ports))=y := by
  induction ts generalizing a with
  | nil => exact ⟨by simp [Wiring.linksFrom],h⟩
  | cons t ts ih =>
    obtain ⟨hh,ht⟩ := h
    obtain ⟨edges,fin⟩ := ih (a:=.exit t) ht
    refine ⟨?_,fin⟩
    intro z hz
    change z∈(a,.pivot t)::Wiring.linksFrom (.exit t) (ts.map ports) at hz
    rcases List.mem_cons.mp hz with rfl|next
    · exact hh
    · exact edges _ next

private theorem fixedPorts (q : ℕ) :
    (diagram q).start=.start ∧ (diagram q).stop=.stop ∧
      (diagram q).bPivot=.pivot .b9 ∧ (diagram q).bExit=.exit .b9 := by
  induction q using diagram.induct with
  | case1 | case2 | case3 | case4 => decide
  | case5 q ih => exact ih

theorem newBitEdges (q : ℕ) :
    ∀ z∈Wiring.newEdges (diagram q), BitEdge (word q z.1) (word q z.2) := by
  obtain ⟨a,b,hA,hB,close⟩ := new_edges q
  obtain ⟨edgesA,finA⟩ := hA.links
  obtain ⟨edgesB,finB⟩ := hB.links
  obtain ⟨p,s,t⟩ := chronology q
  obtain ⟨hs,ht,hp,he⟩ := fixedPorts q
  intro z hz
  simp only [Wiring.newEdges,p,s,t,hs,ht,hp,he,←List.map_append,List.mem_append,
    List.mem_singleton] at hz
  rcases hz with (hz|hz)|rfl
  · exact edgesA z hz
  · exact edgesB z hz
  · exact (finA.symm ▸ finB.symm ▸ close)

end FibRun.Hamilton.Schedule
