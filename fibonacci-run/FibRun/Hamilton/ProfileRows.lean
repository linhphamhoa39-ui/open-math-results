import FibRun.Hamilton.ProfileEdges
import FibRun.Hamilton.Basic

namespace FibRun.Hamilton.LowProfile

def ep (z : ℕ → List ℤ) (q : OneGray.Expr) := profile (q.literal z [])

def facing (i : ℕ) (a : Summary) := if i%2=0 then a else backwards a

@[simp] theorem facing_star (i : ℕ) : facing i star=star := by simp [facing]

@[simp] theorem ep_append (z : ℕ → List ℤ) (a b : OneGray.Expr) :
    ep z (.append a b)=join (ep z a) (ep z b) := trace_append .. 

@[simp] theorem ep_rev (z : ℕ → List ℤ) (a : OneGray.Expr) :
    ep z (.rev a)=backwards (ep z a) := trace_reverse ..

@[simp] theorem ep_orient (z : ℕ → List ℤ) (a : OneGray.Expr) (i : ℕ) :
    ep z (OneGray.orient a i)=facing i (ep z a) := by unfold OneGray.orient facing; split <;> simp

theorem ep_parts (z : ℕ → List ℤ) (es : List OneGray.Expr) :
    ep z (OneGray.parts es)=cat (es.map (ep z)) := by
  suffices h : ∀ a,ep z (es.foldl OneGray.Expr.append a)=join (ep z a) (cat (es.map (ep z))) by
    simpa [OneGray.parts,show ep z OneGray.Expr.empty=none from rfl] using h .empty
  induction es with
  | nil => simp [cat]
  | cons e es ih => intro a; change ep z (es.foldl _ (.append a e))=_; rw [ih,ep_append,join_assoc]; rfl

def run (n : ℕ) (f : ℕ → Summary) := cat ((OneGray.upto n).map f)
def revRun (n : ℕ) (f : ℕ → Summary) := cat ((OneGray.upto n).reverse.map f)

theorem upto_succ (n : ℕ) : OneGray.upto (n+1)=OneGray.upto n++[n+1] := by
  simp [OneGray.upto,List.range_succ]

@[simp] theorem run_zero (f : ℕ → Summary) : run 0 f=none := rfl
@[simp] theorem revRun_zero (f : ℕ → Summary) : revRun 0 f=none := rfl

theorem run_succ (n : ℕ) (f : ℕ → Summary) : run (n+1) f=join (run n f) (f (n+1)) := by
  simp [run,upto_succ,cat_append,show ∀ x:Summary,cat [x]=x by intro x; simp [cat]]

theorem revRun_succ (n : ℕ) (f : ℕ → Summary) : revRun (n+1) f=join (f (n+1)) (revRun n f) := by
  unfold revRun; rw [upto_succ,List.reverse_append]; rfl

theorem run_stable (f : ℕ → Summary) (hf : ∀ j,7≤j→ f j=star) (n : ℕ) (hn : 7≤n) :
    run n f=join (run 6 f) star := by
  induction n,hn using Nat.le_induction with
  | base => rw [show 7=6+1 from rfl,run_succ,hf 7 (by decide)]
  | succ n hn ih => rw [run_succ,hf (n+1) (by omega),ih,join_assoc,join_star]

theorem revRun_stable (f : ℕ → Summary) (hf : ∀ j,7≤j→ f j=star) (n : ℕ) (hn : 7≤n) :
    revRun n f=join star (revRun 6 f) := by
  induction n,hn using Nat.le_induction with
  | base => rw [show 7=6+1 from rfl,revRun_succ,hf 7 (by decide)]
  | succ n hn ih => rw [revRun_succ,hf (n+1) (by omega),ih,←join_assoc,join_star]

inductive Slice where | all | first | tail deriving DecidableEq, Repr

def Slice.view {α : Type} : Slice → List α → List α
  | .all,xs => xs
  | .first,xs => xs.take 1
  | .tail,xs => xs.tail

def dataRow (z : ℕ → List ℤ) (l j : ℕ) :=
    (z l).map (fun y => (((2^j-1)*2^l : ℕ) : ℤ)+y)

def slab (z : ℕ → List ℤ) (l j : ℕ) (view : Slice := .all) : Summary :=
    profile (view.view (dataRow z l j))

@[simp] theorem ep_prefixed (z : ℕ → List ℤ) (r j l : ℕ) :
    ep z (OneGray.prefixedZ r j l)=slab z l j := rfl

@[simp] theorem ep_prefixed_head (z : ℕ → List ℤ) (r j l : ℕ) :
    ep z (OneGray.prefixedZ r j l).first=slab z l j .first := rfl

@[simp] theorem ep_prefixed_tail (z : ℕ → List ℤ) (r j l : ℕ) :
    ep z (OneGray.prefixedZ r j l).tail=slab z l j .tail := rfl

theorem ep_block_orient (z : ℕ → List ℤ) (r j l i : ℕ) :
    ep z (OneGray.block r j l (OneGray.orient (.previousZ l) i))=facing i (slab z l j) := by
  unfold OneGray.orient facing
  split
  · rfl
  · change profile ((z l).reverse.map _)=backwards (profile ((z l).map _))
    rw [List.map_reverse]; apply trace_reverse

def regular (z : ℕ → List ℤ) := (∀ l y,y∈z l → 0≤y) ∧ ∀ l,z l≠[]

private theorem high_entries (z : ℕ → List ℤ) (hz : regular z) (l j : ℕ)
    (hp : 73 < (2^j-1)*2^l) (w : ℤ) (hw : w∈dataRow z l j) : cutoff w=none := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hw
  have h := hz.1 l y hy
  have hi : (73:ℤ)<(((2^j-1)*2^l:ℕ):ℤ) := by exact_mod_cast hp
  unfold cutoff; apply if_neg; omega

theorem slab_all_high (z : ℕ → List ℤ) (hz : regular z) (l j : ℕ) (hp : 73<(2^j-1)*2^l) :
    slab z l j=star := by
  apply trace_high
  · simpa [Slice.view,dataRow] using hz.2 l
  · exact high_entries z hz l j hp

theorem slab_first_high (z : ℕ → List ℤ) (hz : regular z) (l j : ℕ) (hp : 73<(2^j-1)*2^l) :
    slab z l j .first=star := by
  apply trace_high
  · have h : dataRow z l j≠[] := by simpa [dataRow] using hz.2 l
    cases he : dataRow z l j with
    | nil => exact (h he).elim
    | cons _ _ => simp [Slice.view]
  · intro w hw; exact high_entries _ hz _ _ hp _ (List.mem_of_mem_take hw)

theorem slab_tail_dull (z : ℕ → List ℤ) (hz : regular z) (l j : ℕ) (hp : 73<(2^j-1)*2^l) :
    slab z l j .tail=none ∨ slab z l j .tail=star := by
  by_cases ho : (dataRow z l j).tail=[]
  · left; simpa [slab,Slice.view,ho] using (show profile []=none from rfl)
  · right; apply trace_high _ ho; intro w hw; exact high_entries _ hz _ _ hp _ ((List.tail_sublist _).mem hw)

theorem high_of_index {l j : ℕ} (hj : 7≤j) : 73<(2^j-1)*2^l := by
  have h : 2^7≤2^j := Nat.pow_le_pow_right (by decide) hj
  have t : 1≤2^l := Nat.one_le_two_pow
  have w := Nat.mul_le_mul_left (2^j-1) t
  omega

theorem high_of_width {l j : ℕ} (hl : 7≤l) (hj : 1≤j) : 73<(2^j-1)*2^l := by
  have h : 2^7≤2^l := Nat.pow_le_pow_right (by decide) hl
  have t : 2^1≤2^j := Nat.pow_le_pow_right (by decide) hj
  have w := Nat.mul_le_mul_right (2^l) (by omega : 1≤2^j-1)
  omega

end FibRun.Hamilton.LowProfile
