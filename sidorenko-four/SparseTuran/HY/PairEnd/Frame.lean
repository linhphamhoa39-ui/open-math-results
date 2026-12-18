import SparseTuran.HY.Correction

namespace SparseTuran.HY

open Finset

variable {V : Type*} [DecidableEq V]

/-- Local configuration left by the first half of Claim 8. Its two disjoint
two-edges each have precisely three outside edges, including both quadruples. -/
structure PairEnd (H : Hypergraph V) where
  x : V
  y : V
  a : Finset V
  b : Finset V
  D : Fin 2 → Finset V
  xy : x ≠ y
  center : {x,y} ∈ H.edges
  pencil : H.pencil x = {{x,y},a,b}
  a_mem : a ∈ H.edges
  b_mem : b ∈ H.edges
  a_size : a.card = 4
  b_size : b.card = 4
  ab : a ≠ b
  edge : ∀ i, D i ∈ H.edges
  two : ∀ i, (D i).card = 2
  apart : Disjoint (D 0) (D 1)
  away : ∀ i, Disjoint (D i) {x,y}
  left : ∀ i, ¬ Disjoint (D i) a
  right : ∀ i, ¬ Disjoint (D i) b
  boundary_size : ∀ i, (boundary H {D i}).card = 3

end SparseTuran.HY
