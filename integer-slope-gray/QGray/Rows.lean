import QGray.Basic

namespace QGray
open Digit

def row (k : ℕ) (p : Digit × State) := (family p.2 k).map (put p.1)

theorem join10 {s s0 s1 : State} {k : ℕ}
    {x0 x1 x2 : Word}
    (hc : children s=[(d0,s0),(d1,s1)])
    (p0 : Route s1 k x0 x1)
    (p1 : Route s0 k x1 x2)
    : Route s (k+1) (put d1 x0) (put d0 x2) := by
  have a0 := p0.pref d1
  have a1 := p1.pref d0
  have walk := (a0.append a1 (adj_across (d:=d1) (e:=d0) (by rfl) x1))
  have perm : List.Perm [(d1,s1),(d0,s0)] [(d0,s0),(d1,s1)] := by
    classical
    apply List.perm_iff_count.mpr; intro x
    simp only [List.count_cons,List.count_nil]
    omega
  have h := perm.flatMap_right (row k)
  rw [←hc] at h
  apply walk.perm
  simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,row,family] using h

theorem join102 {s s0 s1 s2 : State} {k : ℕ}
    {x0 x1 x2 x3 : Word}
    (hc : children s=[(d0,s0),(d1,s1),(d2,s2)])
    (p0 : Route s1 k x0 x1)
    (p1 : Route s0 k x1 x2)
    (p2 : Route s2 k x2 x3)
    : Route s (k+1) (put d1 x0) (put d2 x3) := by
  have a0 := p0.pref d1
  have a1 := p1.pref d0
  have a2 := p2.pref d2
  have walk := ((a0.append a1 (adj_across (d:=d1) (e:=d0) (by rfl) x1)).append a2 (adj_across (d:=d0) (e:=d2) (by rfl) x2))
  have perm : List.Perm [(d1,s1),(d0,s0),(d2,s2)] [(d0,s0),(d1,s1),(d2,s2)] := by
    classical
    apply List.perm_iff_count.mpr; intro x
    simp only [List.count_cons,List.count_nil]
    omega
  have h := perm.flatMap_right (row k)
  rw [←hc] at h
  apply walk.perm
  simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,row,family] using h

theorem join1023 {s s0 s1 s2 s3 : State} {k : ℕ}
    {x0 x1 x2 x3 x4 : Word}
    (hc : children s=[(d0,s0),(d1,s1),(d2,s2),(d3,s3)])
    (p0 : Route s1 k x0 x1)
    (p1 : Route s0 k x1 x2)
    (p2 : Route s2 k x2 x3)
    (p3 : Route s3 k x3 x4)
    : Route s (k+1) (put d1 x0) (put d3 x4) := by
  have a0 := p0.pref d1
  have a1 := p1.pref d0
  have a2 := p2.pref d2
  have a3 := p3.pref d3
  have walk := (((a0.append a1 (adj_across (d:=d1) (e:=d0) (by rfl) x1)).append a2 (adj_across (d:=d0) (e:=d2) (by rfl) x2)).append a3 (adj_across (d:=d2) (e:=d3) (by rfl) x3))
  have perm : List.Perm [(d1,s1),(d0,s0),(d2,s2),(d3,s3)] [(d0,s0),(d1,s1),(d2,s2),(d3,s3)] := by
    classical
    apply List.perm_iff_count.mpr; intro x
    simp only [List.count_cons,List.count_nil]
    omega
  have h := perm.flatMap_right (row k)
  rw [←hc] at h
  apply walk.perm
  simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,row,family] using h

theorem join2013 {s s0 s1 s2 s3 : State} {k : ℕ}
    {x0 x1 x2 x3 x4 : Word}
    (hc : children s=[(d0,s0),(d1,s1),(d2,s2),(d3,s3)])
    (p0 : Route s2 k x0 x1)
    (p1 : Route s0 k x1 x2)
    (p2 : Route s1 k x2 x3)
    (p3 : Route s3 k x3 x4)
    : Route s (k+1) (put d2 x0) (put d3 x4) := by
  have a0 := p0.pref d2
  have a1 := p1.pref d0
  have a2 := p2.pref d1
  have a3 := p3.pref d3
  have walk := (((a0.append a1 (adj_across (d:=d2) (e:=d0) (by rfl) x1)).append a2 (adj_across (d:=d0) (e:=d1) (by rfl) x2)).append a3 (adj_across (d:=d1) (e:=d3) (by rfl) x3))
  have perm : List.Perm [(d2,s2),(d0,s0),(d1,s1),(d3,s3)] [(d0,s0),(d1,s1),(d2,s2),(d3,s3)] := by
    classical
    apply List.perm_iff_count.mpr; intro x
    simp only [List.count_cons,List.count_nil]
    omega
  have h := perm.flatMap_right (row k)
  rw [←hc] at h
  apply walk.perm
  simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,row,family] using h

theorem join2310 {s s0 s1 s2 s3 : State} {k : ℕ}
    {x0 x1 x2 x3 x4 : Word}
    (hc : children s=[(d0,s0),(d1,s1),(d2,s2),(d3,s3)])
    (p0 : Route s2 k x0 x1)
    (p1 : Route s3 k x1 x2)
    (p2 : Route s1 k x2 x3)
    (p3 : Route s0 k x3 x4)
    : Route s (k+1) (put d2 x0) (put d0 x4) := by
  have a0 := p0.pref d2
  have a1 := p1.pref d3
  have a2 := p2.pref d1
  have a3 := p3.pref d0
  have walk := (((a0.append a1 (adj_across (d:=d2) (e:=d3) (by rfl) x1)).append a2 (adj_across (d:=d3) (e:=d1) (by rfl) x2)).append a3 (adj_across (d:=d1) (e:=d0) (by rfl) x3))
  have perm : List.Perm [(d2,s2),(d3,s3),(d1,s1),(d0,s0)] [(d0,s0),(d1,s1),(d2,s2),(d3,s3)] := by
    classical
    apply List.perm_iff_count.mpr; intro x
    simp only [List.count_cons,List.count_nil]
    omega
  have h := perm.flatMap_right (row k)
  rw [←hc] at h
  apply walk.perm
  simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,row,family] using h

theorem join1320 {s s0 s1 s2 s3 : State} {k : ℕ}
    {x0 x1 x2 x3 x4 : Word}
    (hc : children s=[(d0,s0),(d1,s1),(d2,s2),(d3,s3)])
    (p0 : Route s1 k x0 x1)
    (p1 : Route s3 k x1 x2)
    (p2 : Route s2 k x2 x3)
    (p3 : Route s0 k x3 x4)
    : Route s (k+1) (put d1 x0) (put d0 x4) := by
  have a0 := p0.pref d1
  have a1 := p1.pref d3
  have a2 := p2.pref d2
  have a3 := p3.pref d0
  have walk := (((a0.append a1 (adj_across (d:=d1) (e:=d3) (by rfl) x1)).append a2 (adj_across (d:=d3) (e:=d2) (by rfl) x2)).append a3 (adj_across (d:=d2) (e:=d0) (by rfl) x3))
  have perm : List.Perm [(d1,s1),(d3,s3),(d2,s2),(d0,s0)] [(d0,s0),(d1,s1),(d2,s2),(d3,s3)] := by
    classical
    apply List.perm_iff_count.mpr; intro x
    simp only [List.count_cons,List.count_nil]
    omega
  have h := perm.flatMap_right (row k)
  rw [←hc] at h
  apply walk.perm
  simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,row,family] using h

theorem o_children (c : ℕ) (hc : 2≤c) :
    children (.o c)=[(d0,.z 2),(d1,.o 0),(d2,.z 1),(d3,.o (c-2))] := by
  simp [children,hc,show 1≤c by omega]

theorem z_children (a : ℕ) (ha : 2≤a) :
    children (.z a)=[(d0,.z (a+2)),(d1,.o (2*a)),(d2,.z 1),(d3,.o (2*a-3))] := by
  simp [children,ha]

end QGray
