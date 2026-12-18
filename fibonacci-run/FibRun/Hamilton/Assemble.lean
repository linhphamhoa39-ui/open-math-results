import FibRun.Hamilton.GrayPath
import FibRun.Hamilton.Bits

namespace FibRun.Hamilton
open OneGray

private theorem ascent (m : ℕ) :
    ((List.range (m+1)).filter (fun r => 5≤r && r%4=1)) =
      (upto ((m-1)/4)).map (fun i => 4*i+1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [List.range_succ,List.filter_append,ih]
    by_cases h : 5≤m+1 ∧ (m+1)%4=1
    · have hq : (m+1-1)/4=(m-1)/4+1 := by omega
      rw [hq]; simp [upto,List.range_succ,h.1,h.2,show 4*((m-1)/4+1)+1=m+1 by omega]
    · have hq : (m+1-1)/4=(m-1)/4 := by omega
      rw [hq]; simp [h]; omega

private theorem descent (m : ℕ) :
    ((List.range (m+1)).filter (fun r => 3≤r && r%4=3)) =
      (upto ((m+1)/4)).map (fun i => 4*i-1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [List.range_succ,List.filter_append,ih]
    by_cases h : 3≤m+1 ∧ (m+1)%4=3
    · have hq : (m+1+1)/4=(m+1)/4+1 := by omega
      rw [hq]; simp [upto,List.range_succ,h.1,h.2,show 4*((m+1)/4+1)-1=m+1 by omega]
    · have hq : (m+1+1)/4=(m+1)/4 := by omega
      rw [hq]; simp [h]; omega

private theorem V_bound : ∀ n : ℕ, V n<2^n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n+3 => by rw [V]; have ih := V_bound n; rw [pow_add]; omega

private theorem upEdge {m r : ℕ} (hr : r%4=1) (h : r+4≤m) :
    BitEdge (deltaLast m r) (deltaFirst m (r+4)) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  have h1 : m-r=k+4 := by omega
  have h2 : m-(r+4)=k := by omega
  have h3 : V (k+4) = 2^(k+1)+V (k+1) := by rw [show k+4=(k+1)+3 by omega,V]
  simp only [deltaFirst,deltaLast,show (r+4)%4=1 by omega,if_true,
    show ¬(r%4=1 ∧ r=m-1) by omega,if_false,h1,h2]
  rw [←h3]
  apply bitEdge_symm
  simpa using bitEdge_toggle 0 (k+4) (x:=(V (k+4):ℤ)) (by positivity) (by exact_mod_cast V_bound (k+4))

private theorem downEdge {m r : ℕ} (hr : r%4=3) (h : r+4≤m) :
    BitEdge (deltaLast m (r+4)) (deltaFirst m r) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  have h1 : m-r=k+4 := by omega
  have h2 : m-(r+4)=k := by omega
  have h3 : V (k+4-1)=2^k+V k := by rw [show k+4-1=k+3 by omega,V]
  have small : 2^k+V k < 2^(k+4) := by have := V_bound k; rw [pow_add]; omega
  simp only [deltaFirst,deltaLast,show ¬(r+4)%4=1 by omega,show ¬r%4=1 by omega,
    show ¬(r≠3 ∧ m≤r+2) by omega,false_and,if_false,h1,h2,h3]
  simpa using bitEdge_toggle 0 (k+4) (x:=((2^k+V k:ℕ):ℤ)) (by positivity) (by exact_mod_cast small)

theorem assemble {m : ℕ} (hm : 4≤m)
    (hΔ : ∀ r, 3≤r → r≤m → r%2=1 →
      Trail ((delta m r).literal Z []) (deltaFirst m r) (deltaLast m r)) :
    Trail (Z m) (V (m-1)) (V m) := by
  by_cases hsmall : m≤8
  · interval_cases m <;> constructor <;> first | rfl | decide +kernel
  have hm' : 9≤m := by omega
  let U := (m-1)/4
  let D := (m+1)/4
  let L := fun r => (delta m r).literal Z []
  have up := Trail.consecutive (f:=fun i => L (4*i+1))
    (a:=fun i => deltaFirst m (4*i+1)) (b:=fun i => deltaLast m (4*i+1))
    (n:=U) (by dsimp [U];omega) (by intro i hi h; apply hΔ <;> dsimp [U] at * <;> omega)
    (by intro i hi h; convert upEdge (m:=m) (r:=4*i+1) (by omega) (by dsimp [U] at h;omega) using 1)
  have down := Trail.descending (f:=fun i => L (4*i-1))
    (a:=fun i => deltaFirst m (4*i-1)) (b:=fun i => deltaLast m (4*i-1))
    (n:=D) (by dsimp [D];omega) (by intro i hi h; apply hΔ <;> dsimp [D] at * <;> omega)
    (by intro i hi h; have he : 4*(i+1)-1=(4*i-1)+4 := by omega
        dsimp only; rw [he]; apply downEdge <;> dsimp [D] at * <;> omega)
  have first : deltaFirst m (4*1+1)=(V (m-1):ℤ) := by
    have hg : m-1=(m-5+1)+3 := by omega
    simp only [deltaFirst,show 4*1+1=5 by decide,show 5%4=1 by decide,if_true]
    rw [hg,V]
  have last : deltaLast m (4*1-1)=(V m:ℤ) := by
    have hg : m=(m-3)+3 := by omega
    simp only [deltaLast,show 4*1-1=3 by decide,show ¬(3%4=1 ∧ 3=m-1) by omega,if_false]
    conv_rhs => rw [hg,V]
  dsimp only at up down
  rw [first] at up; rw [last] at down
  have step : BitEdge (deltaLast m (4*U+1)) (if m%4=0 then 1 else 0) ∧
      BitEdge 0 (deltaFirst m (4*D-1)) := by
    have hrs : 5≤4*U+1 ∧ 7≤4*D-1 := by dsimp [U,D]; omega
    have hp : (4*D-1)%4=3 := by omega
    have ht : m%4=0 ∨ m%4=1 ∨ m%4=2 ∨ m%4=3 := by omega
    have hA : m-(4*U+1)=(m+3)%4 := by dsimp [U];omega
    have hB : m-(4*D-1)=(m+1)%4 := by dsimp [D];omega
    unfold deltaFirst deltaLast; dsimp only
    rw [hA,hB]
    rcases ht with h|h|h|h <;> split_ifs <;>
      first | exfalso; omega |
        (have ha : (m+3)%4=(m%4+3)%4 := by omega
         have hb : (m+1)%4=(m%4+1)%4 := by omega
         simp only [ha,hb,h]; decide +kernel)
  rw [Z_eq (by omega)]
  simp only [zeroRule,Id.run,pure,Bind.bind,show ¬m≤2 by omega,show m≠3 by omega,
    if_false,literal_parts,ascent,descent,List.flatMap_append,List.flatMap_map,
    ←List.map_reverse,List.map_map,Function.comp_def]
  by_cases hz : m%4=0
  · have h10 : Trail [1,0] 1 0 := (Trail.single 1).join (Trail.single 0) (by decide +kernel)
    have both := (up.join h10 (by simpa [hz] using step.1)).join down step.2
    simpa [hz,Expr.literal,List.append_assoc,U,D,L] using both
  · have both := (up.join (Trail.single 0) (by simpa [hz] using step.1)).join down step.2
    simpa [hz,Expr.literal,List.append_assoc,U,D,L] using both

end FibRun.Hamilton
