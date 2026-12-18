import QUniform.Buffer.Finite
import QUniform.Parity

namespace QUniform.Buffer
open Splice

private theorem place {k a b h : ℕ} {i : ℤ} {bit : Bool} {xs : List Word}
    (hx : Between xs (bit::lift 4 h (ports k i).1) (bit::lift 4 h (ports k i).2))
    (he : touch bit k i a b=true) : Between xs (lift 5 h a) (lift 5 h b) := by
  change decide (_ ∨ _) = true at he
  obtain ⟨ha,hb⟩|⟨ha,hb⟩ := of_decide_eq_true he
  · simpa [lift,ha,hb] using hx
  · simpa [lift,ha,hb] using hx.reverse

def piece (A B : List Word) : Bool → List Word
  | false => A
  | true => B

private theorem join {r : Rule} (hr : r∈rules) {i j : ℤ}
    (hi : i∈signs) (hj : j∈signs) (hp : i-j∈signs) (hz : r.right=none → j=0)
    (h : ℕ) {A B : List Word}
    (hl : Between A (false::lift 4 h (ports r.left i).1)
      (false::lift 4 h (ports r.left i).2))
    (hR : ∀ k, r.right=some k → Between B (true::lift 4 h (ports k j).1)
      (true::lift 4 h (ports k j).2)) :
    Between ((X r).map (lift 5 h) ++ A ++ if r.right.isSome then B else [])
      (lift 4 (h+1) (ports r.parent (i-j)).1) (lift 4 (h+1) (ports r.parent (i-j)).2) := by
  have cert := step_checked hr hi hj hp hz
  simp only [stepOK,Bool.and_eq_true] at cert
  obtain ⟨hv,ht⟩ := cert
  have sound : ∀ t a b, ink r i j t a b = true →
      Between (t.toList.flatMap (piece A B)) (lift 5 h a) (lift 5 h b) := by
    intro t a b he
    cases t with
    | none => exact Between.single (edge_pad he _)
    | some bit =>
      cases bit with
      | false => simpa [piece] using place hl he
      | true =>
        cases hk : r.right with
        | none => simp [ink,hk] at he
        | some k =>
          have hh : touch true k j a b=true := by simpa [ink,hk] using he
          simpa [piece] using place (hR k hk) hh
  have p := Splice.path (lift 5 h) (piece A B) (ink r i j) sound _ _ _ hv
  have t := (of_decide_eq_true ht).flatMap_right (Splice.interpret (lift 5 h) (piece A B))
  have eqdom : ((components r).flatMap (Splice.interpret (lift 5 h) (piece A B))) =
      (X r).map (lift 5 h) ++ A ++ if r.right.isSome then B else [] := by
    cases hk : r.right <;> simp [components,hk,Splice.interpret,piece,List.flatMap_map,
      Function.comp_def,List.append_assoc] <;> exact List.flatMap_pure_eq_map _ _
  rw [eqdom] at t
  simpa only [lift_parent] using p.perm t

private theorem start_domain (q : ℕ) (s : State) :
    outside q s 1 = initialDomain (ruleOf q s) := by
  cases hk : onOne q s <;> simp [outside_succ,outside_zero,initialDomain,ruleOf,hk,
      List.map_map,Function.comp_def]

private theorem initial_balance (q : ℕ) (hq : 5≤q) (s : State) :
    imbalance q s 5 = initialSign (ruleOf q s) := by
  have bal (z : State) (hz : Good z) : imbalance q z 4 = baseSign (kind z) := by
    have p := (words_perm q hq z hz 0).map sign
    simpa [imbalance,balance,inside,insideKind,outside_zero,baseSign,List.map_append,
      List.map_map,Function.comp_def] using p.sum_eq
  rw [show 5=4+1 by decide,imbalance_succ,bal _ (good_zero _)]
  cases hk : onOne q s with
  | none => simp [initialSign,ruleOf,hk]
  | some z => simp [initialSign,ruleOf,hk,bal _ (good_one _ _ _ hk)]

private theorem init (q : ℕ) (hq : 5≤q) (s : State) (hs : Good s) :
    Between (outside q s 1)
      (lift 4 1 (ports (kind s) (imbalance q s 5)).1)
      (lift 4 1 (ports (kind s) (imbalance q s 5)).2) := by
  rw [initial_balance q hq s,start_domain]
  have cert := initial_checked (ruleOf_mem q hq s hs)
  simp only [initialOK,Bool.and_eq_true] at cert
  obtain ⟨dom,ok⟩ := cert
  exact ⟨_,of_decide_eq_true dom,of_decide_eq_true ok⟩

private theorem sign_mem {q : ℕ} (hq : 5≤q) (z : State) (n : ℕ) : imbalance q z n ∈ signs := by
  have h := imbalance_bounds q (by omega) z n
  simp only [signs,List.mem_cons,List.not_mem_nil,or_false]
  omega

/-- The words outside the four-bit reservoir form a spanning path with the
specified two additional boundary edges. -/
theorem handle (q : ℕ) (hq : 5≤q) (h : ℕ) (s : State) (hs : Good s) :
    Between (outside q s (h+1))
      (lift 4 (h+1) (ports (kind s) (imbalance q s (h+5))).1)
      (lift 4 (h+1) (ports (kind s) (imbalance q s (h+5))).2) := by
  induction h generalizing s with
  | zero => exact init q hq s hs
  | succ h ih =>
    let i := imbalance q (onZero s) (h+5)
    let j := ((onOne q s).map (fun z=>imbalance q z (h+5))).getD 0
    have he : imbalance q s (h+1+5)=i-j := imbalance_succ q s (h+5)
    have hp : i-j∈signs := he ▸ sign_mem hq s _
    have hl := (ih _ (good_zero s)).map (false::·) (fun _ _ e=>edge_cons false e)
    let r := ruleOf q s
    have hr := ruleOf_mem q hq s hs
    rw [he,outside_succ]
    cases hk : onOne q s with
    | none =>
      have hj : j=0 := by simp [j,hk]
      have result := join (r:=r) hr (i:=i) (j:=j) (sign_mem hq _ _)
        (by simp [hj,signs]) hp (fun _=>hj) (h+1) (B:=[]) hl
        (by simp [r,ruleOf,hk])
      simpa [r,ruleOf,hk,lift] using result
    | some z =>
      have hj : j=imbalance q z (h+5) := by simp [j,hk]
      have hh := (ih _ (good_one _ _ _ hk)).map (true::·) (fun _ _ e=>edge_cons true e)
      have result := join (r:=r) hr (i:=i) (j:=j) (sign_mem hq _ _)
        (hj ▸ sign_mem hq z _) hp (by simp [r,ruleOf,hk]) (h+1) hl
        (by intro k hk'; have hk2 : kind z=k := Option.some.inj (by simpa [r,ruleOf,hk] using hk')
            subst k; simpa only [hj] using hh)
      simpa [r,ruleOf,hk,lift] using result

end QUniform.Buffer
