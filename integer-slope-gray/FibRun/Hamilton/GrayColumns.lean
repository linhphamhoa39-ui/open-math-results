import FibRun.Hamilton.GraySchemes
import FibRun.Hamilton.Bits

namespace FibRun.Hamilton
open OneGray

abbrev Fits (k : ℕ) (u : ℤ) := 0≤u ∧ u<(2:ℤ)^k

def Q (j k : ℕ) (u : ℤ) := ((2:ℤ)^j-1)*2^k+u

def slab (k j : ℕ) := (Z k).map (Q j k)

abbrev GoodZ (k : ℕ) := Trail (Z k) (V (k-1)) (V k)

lemma literal_block (a : Expr) (r j k : ℕ) :
    (OneGray.block r j k a).literal Z []=(a.literal Z []).map (Q j k) := by
  unfold OneGray.block Q; simp [Expr.literal,Nat.cast_sub (Nat.one_le_two_pow)]

@[simp] lemma literal_slab (r j k : ℕ) : (prefixedZ r j k).literal Z []=slab k j := literal_block _ _ _ _

lemma literal_tilt (e : Expr) (i : ℕ) :
    (orient e i).literal Z []=if i%2=0 then e.literal Z [] else (e.literal Z []).reverse := by
  unfold orient; split <;> rfl

lemma literal_tiltSlab (r j k i : ℕ) : (OneGray.block r j k (orient (.previousZ k) i)).literal Z []=
    if i%2=0 then slab k j else (slab k j).reverse := by
  rw [literal_block,literal_tilt]; split <;> simp [Expr.literal,slab,List.map_reverse]

private theorem little_bound (w : List Bool) : little w<2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> simp only [little,List.length_cons,pow_succ,Bool.false_eq_true,if_false,if_true] <;> omega

lemma fits_Z {k : ℕ} {u : ℤ} (h : u∈Z k) : Fits k u := by
  obtain ⟨w,_,hl,he⟩ := mem_Z.mp h; rw [←he,←hl]; exact ⟨by positivity,by exact_mod_cast little_bound w⟩

lemma fit_V (k : ℕ) : Fits k (V k) := by
  have hn : V k<2^k := by
    induction k using V.induct with
    | case1 | case2 | case3 => decide
    | case4 n ih => simp [V,pow_add]; omega
  exact ⟨by positivity,by exact_mod_cast hn⟩

lemma fit_Vprev (k : ℕ) : Fits k (V (k-1)) := by
  refine ⟨by positivity,?_⟩; have h := (fit_V (k-1)).2
  exact h.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))

lemma Q_form (j k : ℕ) (u : ℤ) : Q j k u=((2^j-1:ℕ):ℤ)*2^k+u := by
  simp [Q,Nat.cast_sub (Nat.one_le_two_pow)]

lemma slabTrail {k : ℕ} (ih : GoodZ k) (j : ℕ) :
    Trail (slab k j) (Q j k (V (k-1))) (Q j k (V k)) := by
  apply ih.translated
  intro u hu v hv edge
  change BitEdge (Q j k u) (Q j k v)
  rw [Q_form,Q_form]; exact bitEdge_prefix _ _ (fits_Z hu).1 (fits_Z hu).2 (fits_Z hv).1 (fits_Z hv).2 edge

lemma Q_step (j k : ℕ) {u : ℤ} (h : Fits k u) : BitEdge (Q j k u) (Q (j+1) k u) := by
  have p : 1≤(2:ℤ)^j := one_le_pow₀ (by norm_num)
  have pk : 0<(2:ℤ)^k := by positivity
  have hf : Fits (j+k) (Q j k u) := by
    unfold Fits Q; rw [pow_add]; constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr p) pk.le,h.1,h.2]
  have edge := bitEdge_toggle 0 (j+k) hf.1 hf.2
  simp only [Nat.cast_zero,zero_mul,zero_add,one_mul] at edge
  convert edge using 1; unfold Q; rw [pow_succ,pow_add]; ring

lemma Q_across (j k : ℕ) {u : ℤ} (h : Fits k u) : BitEdge (Q j (k+1) u) (Q (j+1) k u) := by
  have e := bitEdge_toggle (2^j-1) k h.1 h.2
  push_cast [Nat.cast_sub (Nat.one_le_two_pow)] at e
  convert e using 1; unfold Q; rw [pow_succ]; ring

lemma head_slab {k : ℕ} (ih : GoodZ k) (j : ℕ) :
    Trail ((slab k j).take 1) (Q j k (V (k-1))) (Q j k (V (k-1))) := (slabTrail ih j).head_one

/-- An alternating row of complete copies of one common lower-width list. -/
lemma slabRow {k n : ℕ} (h : GoodZ k) (s : ℕ → ℕ) (par : ∀ i, 1 ≤ i → s (i+1)%2≠s i%2) (hn : 0<n) :
    Trail ((upto n).flatMap (fun i => if s i%2=0 then slab k i else (slab k i).reverse))
      (if s 1%2=0 then Q 1 k (V (k-1)) else Q 1 k (V k))
      (if s n%2=0 then Q n k (V k) else Q n k (V (k-1))) := by
  exact alternate s hn par (fun j _ _ => slabTrail h j) (fun j _ _ => Q_step j k (fit_Vprev k))
    (fun j _ _ => Q_step j k (fit_V k))

/-- Flat row of singleton suffix words. -/
lemma pointRow {k n : ℕ} (hz : Z k=[0]) (hn : 0<n) :
    Trail ((upto n).flatMap (slab k)) (Q 1 k 0) (Q n k 0) := by
  apply Trail.consecutive (a:=fun j => Q j k 0) (b:=fun j => Q j k 0) hn
  · intro i _ _; simpa [slab,hz] using Trail.single (Q i k 0)
  · intro i _ _; exact Q_step i k ⟨by omega,by positivity⟩

end FibRun.Hamilton
