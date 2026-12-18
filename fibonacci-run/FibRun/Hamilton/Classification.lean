import FibRun.Hamilton.Balance
import FibRun.Hamilton.NewEdges
import FibRun.Hamilton.OrderedCuts
import FibRun.Hamilton.Parity
import FibRun.Hamilton.Patch
import FibRun.Hamilton.PortLift

namespace FibRun.Hamilton
open Schedule

private theorem endpoints : ∀ q,(diagram q).start=.start ∧ (diagram q).stop=.stop
  | 0 | 1 | 2 | 3 => by decide
  | q+4 => endpoints q

/-- The uniform family starts in dimension 13. -/
theorem hamiltonian_large (q : ℕ) : (hostGraph (13+3*q)).IsHamiltonian := by
  let n := 13+3*q
  let d := diagram q
  let v := word q
  have bal := balanced q
  have ends := endpoints q
  have trail : Trail (Z (n+2)) (v d.start) (v d.stop) := by
    change Trail (Z (n+2)) (word q (diagram q).start) (word q (diagram q).stop)
    rw [ends.1,ends.2]
    simpa only [word,show n+2-1=13+3*q+1 by rfl] using gray_Z (n+2)
  have cuts : ((Wiring.ordered d).map (Prod.map v v)).Sublist ((Z (n+2)).zip (Z (n+2)).tail) := by
    change ((spatial q).map (Prod.map (word q) (word q))).Sublist _
    rw [show n+2=15+3*q by dsimp [n];omega]
    exact spatial_in_Z q
  obtain ⟨xs,nd,cover,chain,stop,cut,bridges⟩ :=
    lift_splice_inputs d v n bal trail cuts (newBitEdges q)
  apply host_of_label
  exact Patch.splice_hamiltonian (labelGraph n) d (vertexOf n ∘ v) xs (diagram_connected q) bal
    nd cover chain stop cut bridges (label_card_three (by dsimp [n];omega))

/-- The Hamiltonian classification for every positive dimension of the visible graph. -/
theorem hamiltonian_iff {n : ℕ} (hn : 0<n) :
    (hostGraph n).IsHamiltonian ↔ 4≤n ∧ n%3=1 := by
  refine ⟨necessary hn,?_⟩
  rintro ⟨hmin,hmod⟩
  by_cases hlarge : 13≤n
  · have hn' : n=13+3*((n-13)/3) := by omega
    exact hn' ▸ hamiltonian_large ((n-13)/3)
  · obtain ⟨xs,cert⟩ := Small.exists_small n (by omega)
    exact host_of_certificate cert

/-- A spanning simple cycle has at least three edges, including in dimensions zero and one. -/
theorem spanning_cycle_iff (n : ℕ) :
    (∃ u : Host n, ∃ w : (hostGraph n).Walk u u,w.IsHamiltonianCycle) ↔
      4≤n ∧ n%3=1 := by
  constructor
  · rintro ⟨u,w,hw⟩
    by_cases hz : n=0
    · subst n
      have hc := host_card 0
      have h₁ : (Z (0+2)).length=1 := by decide
      have h₂ := hw.isCycle.three_le_length
      have h₃ := hw.length_eq
      omega
    · exact necessary (by omega) (fun _=>⟨u,w,hw⟩)
  · intro h
    apply (hamiltonian_iff (by omega)).mpr h
    have hh := two_le_length_Z (m:=n+2) (by omega)
    rw [host_card];omega

end FibRun.Hamilton
