import FibRun.IrregularClip
import Mathlib.Data.Nat.Choose.Basic

namespace FibRun.IrregularSeries
open IrregularDegree
noncomputable section

def Rep (k : Key) := LeftT k.1 × GapT k.2.1 × GapT k.2.2.1 × TagT k.2.2.2.1 × RightT k.2.2.2.2
def bucket (k : Key) : Gr (Rep k) :=
  (LeftG k.1).prod ((GapG k.2.1).prod ((GapG k.2.2.1).prod ((TagG k.2.2.2.1).prod (RightG k.2.2.2.2))))

private def combineEquiv {ι κ A B : Type} {U : ι → Type} {V : κ → Type}
    (a : (Σ i,U i) ≃ A) (b : (Σ j,V j) ≃ B) : (Σ q : ι×κ,U q.1 × V q.2) ≃ A×B :=
  Equiv.trans {
    toFun:=fun ⟨⟨i,j⟩,u,v⟩ => (⟨i,u⟩,⟨j,v⟩)
    invFun:=fun (⟨i,u⟩,⟨j,v⟩) => ⟨(i,j),u,v⟩
    left_inv:=by rintro ⟨⟨i,j⟩,u,v⟩; rfl
    right_inv:=by rintro ⟨⟨i,u⟩,⟨j,v⟩⟩; rfl } (a.prodCongr b)

def decode : (Σ k,Rep k) ≃ Mark :=
  (combineEquiv leftEquiv (combineEquiv gapEquiv (combineEquiv gapEquiv (combineEquiv tagEquiv rightEquiv)))).trans
    {toFun:=fun ⟨l,p,e,tg,r⟩ => ⟨l,p,e,tg,r⟩,invFun:=fun m => (m.left,m.p,m.e,m.tag,m.right),
     left_inv:=fun _ => rfl,right_inv:=fun _ => rfl}

theorem decode_dimension (k : Key) (v : Rep k) : (decode ⟨k,v⟩).dimension=(bucket k).w v := by
  obtain ⟨l,p,e,tg,r⟩ := k
  obtain ⟨a,b,c,d,f⟩ := v
  change flank (readLeft l a) + readGap p b + readGap e c + (readTag tg d).core + blocks (readRight r f) =
    (LeftG l).w a + ((GapG p).w b + ((GapG e).w c + ((TagG tg).w d + (RightG r).w f)))
  rw [left_weight,gap_weight,gap_weight,tag_weight,right_weight]
  omega

def markGr : Gr Mark where
  w := Mark.dimension
  fin n := by
    let g := Gr.sigma bucket
    letI : Finite {q : Σ k,Rep k // (bucket q.1).w q.2=n} := g.fin n
    exact Finite.of_equiv _ (gfEquiv decode (fun x => decode_dimension x.1 x.2) n)

def GF (d : ℕ) := (markGr.restrict (fun m => m.imbalance=d)).series

@[simp] theorem coeff_GF (d n : ℕ) :
    PowerSeries.coeff ℚ n (GF d)=(Nat.card {m : Mark // m.dimension=n ∧ m.imbalance=d} : ℚ) := by
  rw [GF,Gr.coeff_series]
  let eqv : {u : {m : Mark // m.imbalance=d} // u.val.dimension=n} ≃
      {m : Mark // m.dimension=n ∧ m.imbalance=d} :=
    {toFun:=fun u => ⟨u.val.val,u.2,u.val.2⟩,invFun:=fun u => ⟨⟨u.val,u.2.2⟩,u.2.1⟩,
     left_inv:=fun _ => rfl,right_inv:=fun _ => rfl}
  exact_mod_cast Nat.card_congr eqv

theorem decode_imbalance (k : Key) (v : Rep k) : (decode ⟨k,v⟩).imbalance=scoreKey k := by
  obtain ⟨l,p,e,tg,r⟩ := k
  obtain ⟨a,b,c,d,f⟩ := v
  change delta (readTag tg d).side (readLeft l a).before (nextGap (readRight r f)) (readGap p b) (readGap e c)
    (readTag tg d).extra=delta (tagKey tg).side (leftKey l) (rightKey r) p.val e.val (tagKey tg).extra
  rw [←delta_cut_params,←delta_cut_sides,gap_flag,gap_flag,lflag,rflag,(tflags tg d).1,(tflags tg d).2]

private theorem restricted_constant {α : Type} (a : Gr α) (P : Prop) [Decidable P] :
    (a.restrict (fun _ => P)).series=if P then a.series else 0 := by
  by_cases h : P
  · rw [if_pos h]
    let e : {_x : α // P} ≃ α :=
      {toFun:=Subtype.val,invFun:=fun x => ⟨x,h⟩,left_inv:=fun _ => rfl,right_inv:=fun _ => rfl}
    exact Gr.iso _ _ e (fun _ => rfl)
  · rw [if_neg h]
    ext n
    letI : IsEmpty {u : {_x : α // P} // (a.restrict (fun _ => P)).w u=n} := ⟨fun u => h u.val.2⟩
    simp [Gr.coeff_series]

def selected (d : ℕ) (k : Key) := (bucket k).restrict (fun _ => scoreKey k=d)

private def spread (d : ℕ) : (Σ k,{_u : Rep k // scoreKey k=d}) ≃
    {u : Σ k,Rep k // scoreKey u.1=d} where
  toFun q := ⟨⟨q.1,q.2.val⟩,q.2.2⟩
  invFun q := ⟨q.val.1,q.val.2,q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def selectedDecode (d : ℕ) :
    (Σ k,{_u : Rep k // scoreKey k=d}) ≃ {m : Mark // m.imbalance=d} :=
  (spread d).trans (decode.subtypeEquiv (fun x => by
    rw [decode_imbalance]))

theorem finite_factor_sum (d : ℕ) : GF d =
    ∑ k : Key, if scoreKey k=d then (bucket k).series else 0 := by
  have h := Gr.iso (Gr.sigma (selected d)) (markGr.restrict (fun m=>m.imbalance=d))
    (selectedDecode d) (by rintro ⟨k,v⟩; exact decode_dimension k v.val)
  rw [GF,←h,Gr.series_sigma]
  apply Finset.sum_congr rfl
  intro k _
  exact restricted_constant _ _

/-- Coefficient of the j-th power after substituting 1+y for the imbalance variable. -/
def momentGF (j : Fin 4) : PS := ∑ d : Fin 4, ((d.val.choose j.val : ℕ) : PS)*GF d.val

theorem moment_buckets (j : Fin 4) :
    momentGF j = ∑ k : Key, (bucket k).series * ((scoreKey k).choose j.val : PS) := by
  simp only [momentGF,finite_factor_sum,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have hs : scoreKey k ≤ 3 := delta_le_three _ _ _ _ _ _
  let v : Fin 4 := ⟨scoreKey k,by omega⟩
  have he (d : Fin 4) : scoreKey k=d.val ↔ d=v := by
    change v.val=d.val ↔ d=v
    rw [Fin.val_eq_val,eq_comm]
  simp only [he,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact mul_comm _ _

end
end FibRun.IrregularSeries
