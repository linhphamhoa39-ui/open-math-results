import FibRun.Hamilton.Host
import FibRun.Hamilton.Gray

namespace FibRun.Hamilton
open RunCount

/-- Hamming wordWeight in a fixed width. The default applies only to integers
which have no bit representation of that width. -/
private noncomputable def wordWeight (m : ℕ) (x : ℤ) : ℕ := by
  classical
  exact if h : ∃ w : List Bool, w.length=m ∧ (little w:ℤ)=x then
    (Classical.choose h).count true else 0

private theorem weight_word (w : List Bool) :
    wordWeight w.length (little w) = w.count true := by
  classical
  have h : ∃ v : List Bool,v.length=w.length ∧ (little v:ℤ)=little w := ⟨w,rfl,rfl⟩
  have hs := Classical.choose_spec h
  simp only [wordWeight,dif_pos h]
  rw [little_injective hs.1 (by exact_mod_cast hs.2)]

private theorem adj_weight {x y : List Bool} (h : AdjIn x y) :
    (x.count true+1)%2 = y.count true%2 := by
  induction h with
  | head b w => cases b <;> simp <;> omega
  | tail b h ih => cases b <;> simp_all <;> omega

private theorem bit_weight {m : ℕ} {x y : ℤ} (hx : Legal m x) (hy : Legal m y) (h : BitEdge x y) :
    (wordWeight m x+1)%2 = wordWeight m y%2 := by
  obtain ⟨u,_,hu,rfl⟩ := hx
  obtain ⟨v,_,hv,rfl⟩ := hy
  have ha := adj_weight ((bitEdge_iff_adjIn (hu.trans hv.symm)).mp h)
  rwa [←weight_word u,←weight_word v,hu,hv] at ha

private def vword : ℕ→List Bool
  | 0=>[] | 1=>[false] | 2=>[false,false]
  | m+3=>vword m++[true,false,false]

private theorem vword_spec : ∀ m, (vword m).length=m ∧ little (vword m)=V m ∧ (vword m).count true=m/3
  | 0 | 1 | 2 => by decide
  | m+3 => by
    obtain ⟨hl,hv,hw⟩ := vword_spec m
    simp [vword,little_append,hl,hv,hw,V,little,Nat.add_comm]

private theorem path_parity {m a b xs} (p : Trail (a::xs) a b)
    (hl : ∀ x∈a::xs, Legal m x) :
    (wordWeight m a+xs.length)%2 = wordWeight m b%2 := by
  induction xs generalizing a with
  | nil =>
    have hb := p.last; simp at hb; subst b; simp
  | cons c cs ih =>
    obtain ⟨he,hs⟩ := List.chain'_cons.mp p.edges
    have h := bit_weight (hl a (by simp)) (hl c (by simp)) he
    have i := ih (a:=c) ⟨hs,rfl,p.last⟩ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons]; omega

private theorem weight_end {m : ℕ} (hm : 1≤m) :
    wordWeight m (V m)=m/3 ∧ wordWeight m (V (m-1))=(m-1)/3 := by
  obtain ⟨hl,hv,hw⟩ := vword_spec m
  obtain ⟨hp,he,hc⟩ := vword_spec (m-1)
  constructor
  · simpa only [hl,hv,hw] using weight_word (vword m)
  · let w := vword (m-1) ++ [false]
    have len : w.length=m := by simp [w,hp]; omega
    have enc : little w=V (m-1) := by simp [w,little_append,little,he]
    have ww := weight_word w
    rw [len,enc] at ww
    simpa [w,hc] using ww

theorem canonical_length_parity (n : ℕ) :
    (Z (n+2)).length%2 = if n%3=1 then 0 else 1 := by
  let m := n+2
  have path := gray_Z m
  obtain ⟨u,us,e⟩ := List.exists_cons_of_ne_nil (Z_ne_nil m)
  have hl (x) (hx : x∈u::us) := @mem_Z m x |>.mp (e ▸ hx)
  rw [e] at path
  have hu := path.head; simp only [List.head?_cons,Option.some.injEq] at hu
  subst u
  have h := path_parity path hl
  obtain ⟨ha,hb⟩ := weight_end (m:=m) (by dsimp [m];omega)
  rw [ha,hb] at h
  change (Z m).length%2=_
  rw [e,List.length_cons]
  dsimp [m] at h
  split <;> omega

private theorem walk_parity {n : ℕ} {u v : Host n} (w : (hostGraph n).Walk u v) :
    (u.val.count true+w.length)%2=v.val.count true%2 := by
  induction w with
  | nil => simp
  | cons he w ih =>
    have := adj_weight he
    rw [SimpleGraph.Walk.length_cons]; omega

theorem necessary {n : ℕ} (hn : 0<n) (h : (hostGraph n).IsHamiltonian) :
    4≤n ∧ n%3=1 := by
  have hc := host_card n
  have htwo := two_le_length_Z (m:=n+2) (by omega)
  obtain ⟨v,w,hw⟩ := h (by omega)
  have he := walk_parity w
  have hlen := hw.length_eq
  have hthree := hw.isCycle.three_le_length
  have hpar := canonical_length_parity n
  have hr : n%3=1 := by split at hpar <;> omega
  refine ⟨?_,hr⟩
  by_contra hl
  have hn' : n=1 := by omega
  subst n
  have base : (Z (1+2)).length=2 := by decide
  omega

end FibRun.Hamilton
