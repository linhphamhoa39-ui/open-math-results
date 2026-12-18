import QUniform.Buffer.Induction

namespace QUniform.Buffer

private def reflected (n : ℕ) : List ℕ := (List.range (2^n)).map fun x => x ^^^ (x/2)

private def cubeStart (z : ℤ) : List Word :=
  ((reflected 4).map fun x=>bits 4 (x ^^^ (ports 5 z).1)).reverse

private theorem cubeStart_ok {z : ℤ} (hz : z∈signs) :
    (cubeStart z).Perm ((K 5).map (bits 4)) ∧
    (cubeStart z).Chain' Edge ∧ (cubeStart z).getLast? = some (bits 4 (ports 5 z).1) := by
  simp only [signs,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl <;> decide

private theorem short_witness (n : Fin 5) :
    ((reflected n).map (bits n)).Perm (Words 5 (.o n) n) ∧
    ((reflected n).map (bits n)).Chain' Edge := by
  have allSmall : ∀ n : Fin 5,
      ((reflected n).map (bits n)).Perm (Words 5 (.o n) n) ∧
      ((reflected n).map (bits n)).Chain' Edge := by decide
  exact allSmall n

private theorem close {A B : List Word} {a b : Word} (p : List Word) (hp : p.Perm A)
    (hc : p.Chain' Edge) (he : p.getLast?=some a) (h : Between B a b) :
    GrayPath (A++B) := by
  obtain ⟨l,hl,hw⟩ := h
  have hwl : (a::l).Chain' Edge :=
    List.Chain'.left_of_append (l₂:=[b]) (by simpa using hw)
  refine ⟨p++l,hp.append hl,hc.append ?_ ?_⟩
  · exact hwl.tail
  · intro x hx y hy
    have hx' : x=a := Option.some.inj (hx.symm.trans he)
    subst x
    cases l with
    | nil => simp at hy
    | cons w l =>
      simp at hy
      subst w
      exact (List.chain'_cons.mp hwl).1

/-- The one-bit Gray path for every slope at least five, in every width. -/
theorem five_up {q : ℕ} (hq : 5≤q) (n : ℕ) : GrayPath (Words q (.o n) n) := by
  by_cases hsmall : n≤4
  · obtain ⟨p,a⟩ := short_witness ⟨n,by omega⟩
    exact ⟨_,p.trans (by rw [short_same q hq n hsmall n]),a⟩
  · obtain ⟨h,rfl⟩ : ∃ h,n=h+5 := ⟨n-5,by omega⟩
    let s := State.o (h+5)
    let z := imbalance q s (h+5)
    have hz : z∈signs := by
      have hsign := imbalance_bounds q (by omega) s (h+5)
      simp only [signs,List.mem_cons,List.not_mem_nil,or_false]
      dsimp [z]; omega
    have hk : kind s=5 := by simp [s,kind]
    obtain ⟨p,c,e⟩ := cubeStart_ok hz
    let pad (w : Word) := w ++ List.replicate (h+1) false
    have H := handle q hq h s (by trivial)
    rw [hk] at H
    have pm : ((cubeStart z).map pad).Perm (inside q s (h+1)) := by
      simpa [inside,insideKind,hk,pad,List.map_map,Function.comp_def] using p.map pad
    have cm : ((cubeStart z).map pad).Chain' Edge :=
      (List.chain'_map pad).mpr (c.imp (fun _ _ a=>edge_pad a _))
    have em : ((cubeStart z).map pad).getLast? = some (lift 4 (h+1) (ports 5 z).1) := by
      simp [List.getLast?_map,e,pad,lift]
    obtain ⟨ls,pl,cl⟩ := close _ pm cm em H
    have w := (words_perm q hq s (by trivial) (h+1)).symm
    exact ⟨ls,pl.trans (by convert w using 2; omega),cl⟩

end QUniform.Buffer
