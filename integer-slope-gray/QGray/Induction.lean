import QGray.Claims
import QGray.Rows

namespace QGray
open Digit

private theorem one_lift {k c : ℕ} {y : Word} (h : Fixed k) (hc : 2≤c)
    (p : Route (.o (c-2)) k (E k) y) :
    Route (.o c) (k+1) (E (k+1)) (put d3 y) ∧
    Route (.o c) (k+1) (F (k+1)) (put d3 y) :=
  ⟨join1023 (o_children c hc) h.o0 h.z2g.rev h.z1.rev p,
   join2013 (o_children c hc) h.z1 h.z2g h.o0.rev p⟩

private theorem zero_lift {k a : ℕ} {y : Word} (h : Stage k) (ha : 2≤a) :
    (Route (.o (2*a-3)) k (E k) y →
      Route (.z a) (k+1) (E (k+1)) (put d3 y) ∧ Route (.z a) (k+1) (F (k+1)) (put d3 y)) ∧
    (Route (.o (2*a-3)) k (F k) y →
      Route (.z a) (k+1) (E (k+1)) (put d3 y) ∧ Route (.z a) (k+1) (F (k+1)) (put d3 y)) := by
  obtain ⟨_,oe,of',ze,zf⟩ := h.joint a ha
  have c := z_children a ha
  exact ⟨fun p=>⟨join1023 c oe zf.rev h.fixed.z1.rev p,join2013 c h.fixed.z1 zf oe.rev p⟩,
    fun p=>⟨join1023 c oe ze.rev h.fixed.z1 p,join2013 c h.fixed.z1 zf of'.rev p⟩⟩

private theorem fixed_step {k : ℕ} (h : Stage k) : Fixed (k+1) := by
  let f := h.fixed
  obtain ⟨_,oe,_,_,zf⟩ := h.joint 2 (by decide)
  have zd := (zero_lift (a:=2) h (by decide)).2 f.o1.rev
  refine {
    o1 := join102 rfl f.o0 f.z2g.rev f.z1.rev
    z1 := join102 rfl f.o2t f.z3t.rev f.z1.rev
    o0 := join10 rfl f.o0 f.z2g.rev
    z2g := join2310 rfl f.z1 f.o1.rev oe zf.rev
    o3 := join2310 rfl f.z1 f.o1.rev f.o0 f.z2g.rev
    z2de := zd.1
    z2df := zd.2
    o2h := join1320 rfl f.o0 f.o0.rev f.z1 f.z2df
    o5h := join1320 rfl f.o0 f.o3.rev f.z1.rev f.z2de
    o2t := (one_lift (c:=2) f (by decide) f.o0).1
    z3t := ((zero_lift (a:=3) h (by decide)).2 f.o3).2
  }

private theorem joint_step {k a : ℕ} (h : Stage k) (ha : 2≤a) : Joint (k+1) a := by
  obtain ⟨y,u,v⟩ := h.pair (a-1) (by omega)
  have e₁ : 2*a-2=2*(a-1) := by omega
  have e₂ : 2*(a+2)-3=2*(a-1)+3 := by omega
  have o := one_lift (c:=2*a) h.fixed (by omega) (e₁ ▸ u)
  have z := (zero_lift (a:=a+2) h (by omega)).1 (e₂ ▸ v)
  exact ⟨put d3 y,o.1,o.2,z.1,z.2⟩

private theorem pair_step {k t : ℕ} (h : Stage k) (ht : 1≤t) : Pair (k+1) t := by
  by_cases e : t=1
  · subst t; exact ⟨H (k+1),(fixed_step h).o2h,(fixed_step h).o5h⟩
  obtain ⟨y,u,v⟩ := h.pair (t-1) (by omega)
  have e₁ : 2*t-2=2*(t-1) := by omega
  have e₂ : 2*t+3-2=2*(t-1)+3 := by omega
  exact ⟨put d3 y,(one_lift (c:=2*t) h.fixed (by omega) (e₁ ▸ u)).1,
    (one_lift (c:=2*t+3) h.fixed (by omega) (e₂ ▸ v)).1⟩

theorem stage_step {k : ℕ} (h : Stage k) : Stage (k+1) :=
  ⟨fixed_step h,fun _ a=>joint_step h a,fun _ t=>pair_step h t⟩

end QGray
