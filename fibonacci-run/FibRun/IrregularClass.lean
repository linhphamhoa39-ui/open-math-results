import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finite.Sum

namespace FibRun.IrregularSeries

abbrev PS := PowerSeries ℚ

/-- A combinatorial class with finitely many objects of any specified weight. -/
structure Gr (α : Type) where
  w : α → ℕ
  fin : ∀ n, Finite {x : α // w x = n}

noncomputable def Gr.series {α} (a : Gr α) : PS := PowerSeries.mk fun n => (Nat.card {x : α // a.w x=n} : ℚ)

@[simp] theorem Gr.coeff_series {α} (a : Gr α) (n : ℕ) :
    PowerSeries.coeff ℚ n a.series=(Nat.card {x : α // a.w x=n} : ℚ) := by simp [Gr.series,PowerSeries.coeff_mk]

def gfEquiv {α β} {w : α → ℕ} {v : β → ℕ} (e : α ≃ β) (h : ∀ x,v (e x)=w x) (n : ℕ) :
    {a : α // w a=n} ≃ {b : β // v b=n} where
  toFun x := ⟨e x, (h x).trans x.2⟩
  invFun y := ⟨e.symm y, by simpa [←h] using y.2⟩
  left_inv x := by simp
  right_inv x := by simp

theorem Gr.iso {α β} (a : Gr α) (b : Gr β) (e : α ≃ β) (h : ∀ x,b.w (e x)=a.w x) :
    a.series=b.series := by
  ext n
  simp only [Gr.coeff_series]
  exact_mod_cast Nat.card_congr (gfEquiv e h n)

def Gr.restrict {α} (a : Gr α) (p : α → Prop) : Gr {x // p x} where
  w x := a.w x
  fin n := by
    letI := a.fin n
    apply Finite.of_injective (fun x : {u : {x // p x} // a.w u.val=n} =>
      (⟨x.val.val,x.2⟩ : {x : α // a.w x=n}))
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : {x : α // a.w x=n} => z.val) h))

private def productFiber {α β} (a : Gr α) (b : Gr β) (n : ℕ) :
    {p : α×β // a.w p.1+b.w p.2=n} ≃
      Σ ij : ↥(Finset.antidiagonal n), {x : α // a.w x=ij.1.1} × {y : β // b.w y=ij.1.2} where
  toFun p := ⟨⟨(a.w p.val.1,b.w p.val.2), Finset.mem_antidiagonal.mpr p.2⟩,⟨p.val.1,rfl⟩,⟨p.val.2,rfl⟩⟩
  invFun p := ⟨(p.2.1.val,p.2.2.val),by rw [p.2.1.2,p.2.2.2]; exact Finset.mem_antidiagonal.mp p.1.2⟩
  left_inv p := rfl
  right_inv p := by
    obtain ⟨⟨⟨i,j⟩,hij⟩,⟨x,hx⟩,⟨y,hy⟩⟩ := p
    change a.w x=i at hx
    change b.w y=j at hy
    subst i j
    rfl

def Gr.prod {α β} (a : Gr α) (b : Gr β) : Gr (α×β) where
  w p := a.w p.1+b.w p.2
  fin n := by
    letI := a.fin
    letI := b.fin
    exact Finite.of_equiv _ (productFiber a b n).symm

theorem Gr.series_prod {α β} (a : Gr α) (b : Gr β) :
    (a.prod b).series=a.series*b.series := by
  classical
  letI := a.fin
  letI := b.fin
  ext n
  simp only [PowerSeries.coeff_mul,Gr.coeff_series]
  change (Nat.card {p : α×β // a.w p.1+b.w p.2=n} : ℚ)=_
  rw [Nat.card_congr (productFiber a b n), Nat.card_sigma]
  simp only [Nat.card_prod,Nat.cast_sum,Nat.cast_mul]
  exact Finset.sum_coe_sort _ (fun (ij : ℕ×ℕ) => (Nat.card {x : α // a.w x=ij.1} : ℚ)*(Nat.card {y : β // b.w y=ij.2} : ℚ))

private def sumFiber {α β} (a : Gr α) (b : Gr β) (n : ℕ) :
    {p : α⊕β // Sum.elim a.w b.w p=n} ≃ {x : α // a.w x=n} ⊕ {y : β // b.w y=n} where
  toFun
    | ⟨.inl x,h⟩ => .inl ⟨x,h⟩
    | ⟨.inr y,h⟩ => .inr ⟨y,h⟩
  invFun
    | .inl x => ⟨.inl x,x.2⟩
    | .inr y => ⟨.inr y,y.2⟩
  left_inv p := by obtain ⟨x,h⟩ := p; cases x <;> rfl
  right_inv p := by cases p <;> rfl

def Gr.sum {α β} (a : Gr α) (b : Gr β) : Gr (α⊕β) where
  w := Sum.elim a.w b.w
  fin n := by
    letI := a.fin n
    letI := b.fin n
    exact Finite.of_equiv _ (sumFiber a b n).symm

theorem Gr.series_sum {α β} (a : Gr α) (b : Gr β) : (a.sum b).series=a.series+b.series := by
  letI := a.fin
  letI := b.fin
  ext n
  simp only [map_add,Gr.coeff_series]
  change (Nat.card {p : α⊕β // Sum.elim a.w b.w p=n} : ℚ)=_
  rw [Nat.card_congr (sumFiber a b n),Nat.card_sum,Nat.cast_add]

def Gr.atom (n : ℕ) : Gr Unit where
  w _ := n
  fin _ := inferInstance

theorem Gr.series_atom (k : ℕ) : (Gr.atom k).series=PowerSeries.X^k := by
  classical
  ext n
  simp only [PowerSeries.coeff_X_pow,Gr.coeff_series]
  by_cases h : n=k
  · subst n
    let e : {u : Unit // (Gr.atom k).w u=k} ≃ Unit :=
      {toFun:=fun x => x.val,invFun:=fun x => ⟨x,rfl⟩,left_inv:=fun _ => rfl,right_inv:=fun _ => rfl}
    rw [Nat.card_congr e]
    simp
  · haveI : IsEmpty {x : Unit // (Gr.atom k).w x=n} := ⟨fun x => h x.2.symm⟩
    simp [h,Ne.symm h]

def Gr.transport {α β} (a : Gr α) (e : β ≃ α) : Gr β where
  w x := a.w (e x)
  fin n := by letI := a.fin n; exact Finite.of_equiv _ (gfEquiv e (fun _ => rfl) n).symm

theorem Gr.series_transport {α β} (a : Gr α) (e : β ≃ α) :
    (a.transport e).series=a.series := Gr.iso _ _ e (fun _ => rfl)

private def sigmaFiber {ι : Type} {α : ι → Type} (a : ∀ i,Gr (α i)) (n : ℕ) :
    {p : Σ i,α i // (a p.1).w p.2=n} ≃ Σ i,{x : α i // (a i).w x=n} where
  toFun | ⟨⟨i,x⟩,h⟩ => ⟨i,x,h⟩
  invFun | ⟨i,x,h⟩ => ⟨⟨i,x⟩,h⟩
  left_inv _ := rfl
  right_inv _ := rfl

def Gr.sigma {ι : Type} [Fintype ι] {α : ι → Type} (a : ∀ i,Gr (α i)) : Gr (Σ i,α i) where
  w p := (a p.1).w p.2
  fin n := by
    letI (i : ι) := (a i).fin n
    exact Finite.of_equiv _ (sigmaFiber a n).symm

theorem Gr.series_sigma {ι : Type} [Fintype ι] {α : ι → Type} (a : ∀ i,Gr (α i)) :
    (Gr.sigma a).series=∑ i,(a i).series := by
  ext n
  letI (i : ι) := (a i).fin n
  simp only [map_sum,Gr.coeff_series]
  change (Nat.card {p : Σ i,α i // (a p.1).w p.2=n} : ℚ)=_
  rw [Nat.card_congr (sigmaFiber a n),Nat.card_sigma,Nat.cast_sum]

/-- Partition by a finite-valued feature without any unproved assumptions on
the size of the fiber. -/
theorem Gr.classify {α ι : Type} [Fintype ι] (a : Gr α) (f : α → ι) :
    a.series=∑ i,(a.restrict (fun x => f x=i)).series := by
  rw [←Gr.series_sigma]
  let e : α ≃ Σ i,{x : α // f x=i} :=
    { toFun:=fun x => ⟨f x,x,rfl⟩,invFun:=fun y => y.2.val,left_inv:=fun _ => rfl,
      right_inv:=by rintro ⟨i,x,h⟩; subst i; rfl }
  exact Gr.iso _ _ e (fun _ => rfl)

def Gr.line (d : ℕ) (hd : 0<d) : Gr ℕ where
  w k := d*k
  fin n := by
    apply Finite.of_injective (fun k : {k : ℕ // d*k=n} => (⟨k.val, by
      have := Nat.mul_le_mul_right k.val (show 1≤d by omega)
      simp only [Nat.one_mul] at this
      omega⟩ : Fin (n+1)))
    intro k l h
    exact Subtype.ext (Fin.mk.inj h)

theorem Gr.geom (d : ℕ) (hd : 0<d) :
    (Gr.line d hd).series = 1+PowerSeries.X^d*(Gr.line d hd).series := by
  let g := Gr.line d hd
  let rhs := (Gr.atom 0).sum ((Gr.atom d).prod g)
  let e : ℕ ≃ (Unit ⊕ (Unit × ℕ)) :=
    {toFun:=fun k => match k with | 0 => .inl () | j+1 => .inr ((),j),
     invFun:=fun k => match k with | .inl _ => 0 | .inr (_,j) => j+1,
     left_inv:=by intro k; cases k <;> rfl,
     right_inv:=by intro k; rcases k with _|⟨_,k⟩ <;> rfl}
  have hi := Gr.iso g rhs e (by intro k; cases k <;> simp [g,rhs,e,Gr.line,Gr.atom,Gr.prod,Gr.sum,Nat.mul_succ,Nat.add_comm])
  simpa [rhs,Gr.series_sum,Gr.series_prod,Gr.series_atom] using hi

end FibRun.IrregularSeries
