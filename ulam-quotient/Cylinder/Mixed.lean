import Cylinder.Symmetry
import Cylinder.Statement
import Cylinder.Uniform

namespace Cylinder

private theorem listed_even {e c : Nat} (hn : (modulus e)%2=0) (h : Listed e c) : c%2=0 := by
  obtain ⟨p,q,r,rfl,_,_,hr,_⟩ := h
  change (modulus e)%2=0 at hn
  change (p*period e+q*modulus e+r)%2=0
  simp [period,Nat.add_mod,Nat.mul_mod,hn,hr]

/-- Any element with an even first coefficient is forced onto a listed odd row. -/
private theorem even_residue {e d r : Nat} (hn : (modulus e)%2=0)
    (H : ConjectureAt e (IsUlam (modulus e))) (hr : r%2=0) (hl : r≤d) (hb : r<2^e+2)
    (hU : IsUlam (modulus e) d r) :
    Listed e (d-1) ∧ r=(d-1)%(modulus e) ∧ d%2=1 := by
  have hs := H (r/2) (d-r)
  rw [show 2*(r/2)=r by omega, Nat.add_sub_of_le hl, Nat.mod_eq_of_lt hb] at hs
  obtain ⟨c,hc,hd,hr⟩ := hs.mp hU
  have he := listed_even hn hc
  simpa [hd, he, Nat.add_mod] using (show Listed e c ∧ r=c%(modulus e) ∧ (c+1)%2=1 from
    ⟨hc,hr,by omega⟩)

/-- Cancellation in a single residue interval. -/
private theorem residue_one {n d r : Nat} (hr : 0<r) (hd : r≤d) (hb : r<n)
    (h : (d-r)%n=(d-1)%n) : r=1 := by
  have h' : (d-r)%n=(d-r+(r-1))%n := by simpa [show d-r+(r-1)=d-1 by omega] using h
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show r-1<n by omega)] at h'
  have hm := Nat.mod_lt (d-r) (show 0<n by omega)
  by_cases lt : (d-r)%n+(r-1)<n
  · rw [Nat.mod_eq_of_lt lt] at h'; omega
  · have wrap : ((d-r)%n+(r-1))%n = (d-r)%n+(r-1)-n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- The generator-exchange symmetry identifies odd-residue members of an odd row. -/
private theorem odd_residue {e d r : Nat} (hn : (modulus e)%2=0)
    (H : ConjectureAt e (IsUlam (modulus e)))
    (hr : r%2=1) (hdo : d%2=1) (hl : r≤d) (hb : r<2^e+2)
    (hU : IsUlam (modulus e) d r) : Listed e (d-1) ∧ r=1 := by
  have hs := isUlam_swap (modulus_gt_one e) r (d-r)
  rw [Nat.add_sub_of_le hl, Nat.mod_eq_of_lt hb] at hs
  have hm := modulus_gt_one e
  have hdiv : 2 ∣ 2^e+2 := Nat.dvd_of_mod_eq_zero hn
  have hpar : ((d-r)%(modulus e))%2=0 := by rw [Nat.mod_mod_of_dvd _ hdiv]; omega
  have h := even_residue hn H hpar (Nat.le_trans (Nat.mod_le ..) (Nat.sub_le d r))
    (Nat.mod_lt _ (by omega)) (hs.mp hU)
  exact ⟨h.1,residue_one (by omega) hl hb h.2.1⟩

/-- Each listed coefficient supplies the two mixed elements related by exchange. -/
theorem listed_members {e c : Nat} (hn : (modulus e)%2=0)
    (H : ConjectureAt e (IsUlam (modulus e)))
    (hc : Listed e c) : IsUlam (modulus e) (c+1) (c%(modulus e)) ∧ IsUlam (modulus e) (c+1) 1 := by
  have he := listed_even hn hc
  have hl := H (c/2) 1
  rw [show 2*(c/2)=c by omega] at hl
  have h := hl.mpr ⟨c,hc,rfl,rfl⟩
  have h' := (isUlam_swap (modulus_gt_one e) c 1).mp h
  exact ⟨h,by simpa [Nat.mod_eq_of_lt (modulus_gt_one e)] using h'⟩

private def mixedPair (n D j : Nat) : Point × Point :=
  order (j,(j-1)%n) (D-j,1)

section Splits

variable {e D : Nat}
variable (hn : 5<(modulus e)) (heven : (modulus e)%2=0) (hD : D%2=0)
variable (H : ConjectureAt e (IsUlam (modulus e)))

include hn heven H in
private theorem split_rep {j : Nat} (hj : MixedSplit e D 5 j) :
    Rep (modulus e) D 5 (mixedPair (modulus e) D j) := by
  obtain ⟨hpos,hlt,hr,hL,hR⟩ := hj
  have l := (listed_members heven H hL).1
  have r := (listed_members heven H hR).2
  rw [show j-1+1=j by omega] at l
  rw [show D-j-1+1=D-j by omega] at r
  have hmod : ((j-1)%(modulus e)+1)%(modulus e)=5 := by
    rw [Nat.mod_add_mod, show j-1+1=j by omega]; exact hr
  have diff : (j-1)%(modulus e)≠1 := by intro h; rw [h,Nat.mod_eq_of_lt (by omega)] at hmod; contradiction
  exact rep_order (a:=(j,(j-1)%(modulus e))) (b:=(D-j,1)) hlt (by simp; omega)
    (by simp; omega) hmod (fun h => diff (Prod.mk.inj h).2) l r

include heven hD H in
private theorem identify_split {a b : Point}
    (hUa : IsUlam (modulus e) a.1 a.2) (hUb : IsUlam (modulus e) b.1 b.2) (hd : a.1+b.1=D)
    (hr : (a.2+b.2)%(modulus e)=5) (ha : a.2%2=0) :
    MixedSplit e D 5 a.1 ∧ a=(a.1,(a.1-1)%(modulus e)) ∧ b=(D-a.1,1) := by
  obtain ⟨apos,ab,al⟩ := isUlam_reachable hUa
  obtain ⟨bpos,bb,bl⟩ := isUlam_reachable hUb
  obtain ⟨hL,ar,ad⟩ := even_residue heven H ha al ab hUa
  have hpar := congrArg (·%2) hr
  change ((a.2+b.2)%(modulus e))%2=1 at hpar
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero heven)] at hpar
  obtain ⟨hR,br⟩ := odd_residue heven H (by omega) (by omega) bl bb hUb
  have bdeg : D-a.1=b.1 := by omega
  have aj : a.1%(modulus e)=5 := by rw [ar,br,Nat.mod_add_mod,show a.1-1+1=a.1 by omega] at hr; exact hr
  exact ⟨⟨apos,by omega,aj,hL,by rwa [bdeg]⟩,Prod.ext rfl ar,Prod.ext bdeg.symm br⟩

include heven hD H in
private theorem rep_split {p : Point × Point} (h : Rep (modulus e) D 5 p) :
    ∃ j, MixedSplit e D 5 j ∧ p = mixedPair (modulus e) D j := by
  obtain ⟨a,b⟩ := p
  obtain ⟨_,_,hd,ho,hr,hUa,hUb⟩ := h
  dsimp only at hd ho hr hUa hUb
  by_cases ha : a.2%2=0
  · obtain ⟨hs,ea,eb⟩ := identify_split heven hD H hUa hUb hd hr ha
    exact ⟨a.1,hs,by unfold mixedPair; rw [←ea,←eb]; simp [order,ho]⟩
  · have hpar := congrArg (·%2) hr
    change ((a.2+b.2)%(modulus e))%2=1 at hpar
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero heven)] at hpar
    obtain ⟨hs,eb,ea⟩ := identify_split heven hD H hUb hUa (by omega)
      (by rwa [Nat.add_comm]) (by omega)
    exact ⟨b.1,hs,by unfold mixedPair; rw [←eb,←ea]; simp [order,before_asymm ho]⟩

include hn heven hD H in
/-- The two opposite mixed orientations give a bijection between admissible
splittings of an odd-odd target and the degrees in `MixedSplit`. -/
theorem forced_odd_pair (hu : ∃ j, MixedSplit e D 5 j ∧ ∀ i, MixedSplit e D 5 i → i=j) :
    IsUlam (modulus e) D 5 := by
  obtain ⟨j,hj,hu⟩ := hu
  refine (isUlam_iff ..).mpr ⟨hn,Or.inr ⟨mixedPair (modulus e) D j,split_rep hn heven H hj,?_⟩⟩
  intro p hp
  obtain ⟨i,hi,rfl⟩ := rep_split heven hD H hp
  rw [hu i hi]

end Splits
end Cylinder
