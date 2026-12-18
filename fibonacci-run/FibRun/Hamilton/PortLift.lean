import FibRun.Hamilton.Certificate
import FibRun.Hamilton.Wiring
import FibRun.Hamilton.Gray

namespace FibRun.Hamilton
open Splice Wiring

private theorem mass_zero_iff {β : Type*} (f : β→ℕ) (es : List (β×β)) :
    mass f es=0 ↔ ∀ z∈es, f z.1=0 ∧ f z.2=0 := by
  induction es with
  | nil => simp [mass]
  | cons e es ih => obtain ⟨a,b⟩ := e; simp [mass,ih,and_assoc]

private theorem new_endpoints {β : Type*} (d : Layout β) (v : β→ℤ) (n : ℕ)
    (bal : Balanced d) (hs : v d.start ∈ Z (n+2)) (ht : v d.stop∈Z (n+2))
    (cuts : ((ordered d).map (Prod.map v v)).Sublist ((Z (n+2)).zip (Z (n+2)).tail)) :
    ∀ z∈newEdges d, v z.1∈Z (n+2) ∧ v z.2∈Z (n+2) := by
  let f := fun p=>if v p∈Z (n+2) then 0 else 1
  have mzero : mass f (ordered d)=0 := by
    apply (mass_zero_iff _ _).mpr
    intro z hz
    have hm : (v z.1,v z.2) ∈ (ordered d).map (Prod.map v v) := List.mem_map.mpr ⟨z,hz,rfl⟩
    have h := List.of_mem_zip (cuts.mem hm)
    have h₁ : v z.1∈Z (n+2) := h.1
    have h₂ : v z.2∈Z (n+2) := List.mem_of_mem_tail h.2
    simp [f,h₁,h₂]
  have hh := mass_newEdges d bal f
  rw [mzero,show f d.start=0 by simp [f,hs],show f d.stop=0 by simp [f,ht]] at hh
  intro z hz
  simpa [f] using (mass_zero_iff f _).mp hh z hz

theorem label_card_three {n : ℕ} (hn : 2≤n) : 3≤Fintype.card (Label n) := by
  have h₀ : (0:ℤ)∈Z (n+2) := mem_Z.mpr (legal_zero _)
  have h₁ : (1:ℤ)∈Z (n+2) := mem_Z.mpr (legal_one (by omega))
  have h₂ : (2:ℤ)∈Z (n+2) := by
    apply mem_Z.mpr
    apply legal_of_fiber (r:=n+1) (j:=1) ⟨by omega,by omega,by omega⟩
    exact ⟨0,legal_zero _,by simp [offset,show n+2-(n+1)=1 by omega]⟩
  have h : ({0,1,2} : Finset ℤ) ⊆ (Z (n+2)).toFinset := by
    intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> simpa
  have hh := Finset.card_le_card h
  have eqv := Fintype.card_congr (hostIso n).toEquiv
  rw [host_card] at eqv
  rw [List.toFinset_card_of_nodup (nodup_Z _)] at hh
  have hcard : ({0,1,2} : Finset ℤ).card=3 := by decide
  omega

/-- Restrict every active port and every vertex of the canonical integer path to the finite host.
The multiplicity identity guarantees that both endpoints of every bridge come from the path. -/
theorem lift_splice_inputs {β : Type*} (d : Layout β) (v : β→ℤ) (n : ℕ)
    (bal : Balanced d) (trail : Trail (Z (n+2)) (v d.start) (v d.stop))
    (cuts : ((ordered d).map (Prod.map v v)).Sublist ((Z (n+2)).zip (Z (n+2)).tail))
    (bridges : ∀ z∈newEdges d, BitEdge (v z.1) (v z.2)) :
    let f := vertexOf n ∘ v
    ∃ xs : List (Label n), (f d.start::xs).Nodup ∧ (∀ u,u∈f d.start::xs) ∧
      (f d.start::xs).Chain' (labelGraph n).Adj ∧ (f d.start::xs).getLast?=some (f d.stop) ∧
      ((ordered d).map (Prod.map f f)).Sublist ((f d.start::xs).zip xs) ∧
      (∀ z∈newEdges d,(labelGraph n).Adj (f z.1) (f z.2)) := by
  let f := vertexOf n ∘ v
  obtain ⟨a,rest,ee⟩ := List.exists_cons_of_ne_nil (Z_ne_nil (n+2))
  have ha := trail.head
  rw [ee,List.head?_cons,Option.some.injEq] at ha
  subst a
  have eqpath : (Z (n+2)).map (vertexOf n)=f d.start :: rest.map (vertexOf n) := by rw [ee];rfl
  have hs : v d.start ∈ Z (n+2) := by rw [ee]; simp
  have ht : v d.stop ∈ Z (n+2) := List.mem_of_getLast? trail.last
  have hcut := cuts.map (Prod.map (vertexOf n) (vertexOf n))
  rw [List.map_map,←List.zip_map,ee,List.tail_cons] at hcut
  have sub : ((ordered d).map (Prod.map f f)).Sublist ((f d.start::rest.map (vertexOf n)).zip (rest.map (vertexOf n))) := hcut
  refine ⟨rest.map (vertexOf n),?_,?_,?_,?_,sub,?_⟩
  · rw [←eqpath]; exact label_nodup (fun _ h=>h) (nodup_Z _)
  · rw [←eqpath]; exact label_all (fun _ h=>h)
  · rw [←eqpath]; exact label_chain (fun _ h=>h) trail.edges
  · rw [←eqpath,List.getLast?_map,trail.last];rfl
  · intro z hz
    obtain ⟨hx,hy⟩ := new_endpoints d v n bal hs ht cuts z hz
    change BitEdge (vertexOf n (v z.1)).val (vertexOf n (v z.2)).val
    rw [vertex_val hx,vertex_val hy]; exact bridges z hz

end FibRun.Hamilton
