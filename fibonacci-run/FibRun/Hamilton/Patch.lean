import FibRun.Hamilton.CutPath

namespace FibRun.Hamilton.Patch
open Splice Wiring Incidence

variable {α β : Type*} [DecidableEq α] [Fintype α]

omit [Fintype α] in
private theorem neighbor_length (v : α) (es : List (α×α)) :
    (neighbors v es).length=mass (fun x => if x=v then 1 else 0) es := by
  induction es with
  | nil => rfl
  | cons edge es ih => cases edge; simp only [neighbors,mass,List.length_append,ih]; split_ifs <;> simp

omit [Fintype α] in
private theorem neighbor_mono (f : α → Bool) (es : List (α × α)) :
    (∀ v, ∀ u∈neighbors v es, f v=f u) ↔ mono f es := by
  constructor
  · intro hh
    have incident {a b : α} (hp : (a,b)∈es) : b∈neighbors a es := by
      induction es with
      | nil => simp at hp
      | cons e es ih =>
        obtain ⟨u,w⟩ := e
        rcases List.mem_cons.mp hp with he|he
        · cases he; simp [neighbors]
        · have hb := ih (by intro v t ht; exact hh v t (by simp [neighbors,ht])) he
          simp [neighbors,hb]
    rintro ⟨a,b⟩ hp; exact hh _ _ (incident hp)
  · intro hm v u hu
    induction es with
    | nil => simp [neighbors] at hu
    | cons e es ih =>
      obtain ⟨a,b⟩ := e
      obtain ⟨hh,hs⟩ := (mono_cons _ _ _ _).mp hm
      simp only [neighbors,List.mem_append] at hu
      rcases hu with (h|h)|h
      · split at h <;> simp_all
      · split at h <;> simp_all
      · exact ih hs h

omit [Fintype α] in
private theorem subgraph {G : SimpleGraph α} (es : List (α×α))
    (h : ∀ p∈es, G.Adj p.1 p.2) (v u : α) (hu : u∈neighbors v es) : G.Adj v u := by
  induction es with
  | nil => simp [neighbors] at hu
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    have hab := h (a,b) (by simp)
    simp only [neighbors,List.mem_append] at hu
    rcases hu with (he|he)|he
    · split at he <;> simp_all
    · split at he <;> simp_all [SimpleGraph.adj_comm]
    · exact ih (fun p hp => h _ (by simp [hp])) he

/-- Replacing an ordered sublist of edges of a spanning simple path by the
chronological bridges gives a Hamilton cycle whenever the port diagram is
connected and balanced. Distinct ports may represent the same original vertex. -/
theorem splice_hamiltonian (G : SimpleGraph α) (d : Layout β) (v : β→α) (xs : List α)
    (connected : d.connected) (bal : Balanced d)
    (nd : (v d.start::xs).Nodup) (full : ∀ u, u∈v d.start::xs)
    (chain : (v d.start::xs).Chain' G.Adj) (stop : (v d.start::xs).getLast? = some (v d.stop))
    (cuts : ((ordered d).map (Prod.map v v)).Sublist ((v d.start::xs).zip xs))
    (bridges : ∀ z∈newEdges d, G.Adj (v z.1) (v z.2))
    (three : 3≤Fintype.card α) : G.IsHamiltonian := by
  let start := v d.start
  let space := (ordered d).map (Prod.map v v)
  let added := (newEdges d).map (Prod.map v v)
  have he : terminal start xs=v d.stop := Option.some.inj ((terminal_last _ _).symm.trans stop)
  obtain ⟨keep,split⟩ := find_split start xs space (by simpa only [oldEdges_zip] using cuts)
  let N := fun u => neighbors u (keep++added)
  refine hamiltonian_of_incidences G N ?_ (count_symm _) ?_ three ?_
  · change ∀ u,(neighbors u (keep++added)).length=2
    intro u
    let f := fun x : α => if x=u then 1 else 0
    have hkeep := split.masses f
    have hnew := mass_newEdges d bal (f∘v)
    have hsum := path_mass start xs f
    have one : ((start::xs).map f).sum=1 := by
      have eqc (l : List α) : (l.map f).sum=l.count u := by
        induction l with
        | nil => simp
        | cons x l ih =>
          rw [List.map_cons,List.sum_cons,ih,List.count_cons]
          by_cases hx : x=u
          · subst x; simp [f,Nat.one_add]
          · simp [f,hx,Ne.symm hx]
      rw [eqc]; exact le_antisymm (List.nodup_iff_count_le_one.mp nd u) (List.count_pos_iff.mpr (full u))
    rw [one,he] at hsum
    rw [neighbor_length,mass_append]
    change mass f keep + mass f added = 2
    dsimp only [space] at hkeep
    dsimp only [added]
    rw [mass_map] at hkeep ⊢
    dsimp only [Function.comp_apply] at hnew
    dsimp only [start] at hsum hkeep
    omega
  · intro f hh
    have hmono := (neighbor_mono f _).mp hh
    obtain ⟨hk,hb⟩ := (mono_append _ _ _).mp hmono
    have old := split.spans_mono f hk
    rw [he] at old
    have o : mono (f∘v) (spans d.start (ordered d) d.stop) :=
      (mono_map ..).mp (by rw [spans_map]; exact old)
    have nw : mono (f∘v) (newEdges d) := (mono_map ..).mp hb
    obtain ⟨dw,bs,bm,be⟩ := of_color d (f∘v) o nw
    have unif := connected (f∘v) dw
    have centre := Strip.all_last unif.2.1
    have bp : (f∘v) d.bPivot=(f∘v) d.bExit := by grind
    have hspace : mono (f∘v) (ordered d) := by
      simp only [ordered,mono_append,mono_cons]
      exact ⟨⟨mono_of_all _ _ _ unif.1,mono_of_all _ _ _ unif.2.1⟩,bp,by simp [mono]⟩
    have oldMono := split.restore_mono f hk ((mono_map ..).mpr hspace)
    intro u w
    exact (path_color start xs f oldMono u (full u)).trans (path_color start xs f oldMono w (full w)).symm
  · apply subgraph
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact split.keeps_edges chain p h
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h; exact bridges q hq

end FibRun.Hamilton.Patch
