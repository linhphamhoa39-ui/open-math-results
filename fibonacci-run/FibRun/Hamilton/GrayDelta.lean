import FibRun.Hamilton.GrayInterior
import FibRun.Hamilton.GrayBoundary

namespace FibRun.Hamilton
open OneGray

private theorem delta_3 {m : ℕ} (hm : 4≤m) (ih : ∀ k<m, GoodZ k) :
    Trail ((delta m 3).literal Z []) (deltaFirst m 3) (deltaLast m 3) := by
  have g := slabTrail (ih (m-3) (by omega)) 1
  simpa [delta,Id.run,literal_slab,deltaFirst,deltaLast,Q] using g

/-- All six branches of the literal odd-pivot rule have the advertised one-bit path
and the appropriate end words. -/
theorem deltaTrail {m r : ℕ} (hm : 4≤m) (hr : 3≤r) (hle : r≤m) (ho : r%2=1)
    (ih : ∀ k<m, GoodZ k) : Trail ((delta m r).literal Z []) (deltaFirst m r) (deltaLast m r) := by
  by_cases three : r=3
  · subst r; exact delta_3 hm ih
  have hr' : 5≤r := by omega
  simp only [delta,Id.run,pure,Bind.bind,if_neg three]
  split
  · rename_i h; simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
    obtain ⟨mode,notLast⟩ := h
    let k := m-r
    let a := (r-3)/2
    have he := ordinaryAscending (k:=k) (a:=a) (by dsimp [a]; omega) (ih k (by dsimp [k]; omega)) (ih (k+1) (by dsimp [k]; omega))
    have ha : (r-1)/2=a+1 := by dsimp [a]; omega
    simp only [Expr.literal,literal_parts,List.flatMap_map,Function.comp_def,literal_tiltSlab,ha]
    simpa [deltaFirst,deltaLast,mode,notLast,k,a,Q] using he
  rename_i nongeneric
  simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at nongeneric
  split
  · rename_i last; have hm' : 6≤m := by omega
    let a := (m-4)/2
    have ha : 0<a := by dsimp [a]; omega
    have hmid : (m-2)/2=a+1 := by dsimp [a]; omega
    by_cases mode : r%4=1
    · have t := evenBoundary (a:=a) ha (fun i => i-1) (by intro i hi; dsimp; omega) (by dsimp [a]; omega)
      change Trail _ 4 3 at t
      have h1 : Trail (slab 0 1) 1 1 := Trail.single _
      have all := t.join h1 (bitEdge_symm (Q_step 1 0 (u:=0) ⟨by omega,by decide⟩))
      simp only [if_pos mode,Expr.literal,literal_parts,List.flatMap_map,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,literal_slab,literal_tilt,Function.comp_def,hmid]
      simpa [deltaFirst,deltaLast,mode,show r=m-1 from last,show (m-1)%4=1 by omega,show m-(m-1)=1 by omega,V,a,List.append_assoc] using all
    · have t := evenBoundary (a:=a) ha id (by intro i hi; dsimp; omega) (by dsimp [id,a]; omega)
      change Trail _ 4 2 at t
      simp only [if_neg mode,Expr.literal,literal_parts,List.flatMap_map,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,literal_slab,literal_tilt,Function.comp_def,hmid]
      simpa [deltaFirst,deltaLast,mode,three,show m≤r+2 by omega,show m-r=1 by omega,V,a,List.append_assoc] using t
  split
  · rename_i lim
    have mode : ¬r%4=1 := by omega
    let a := (m-5)/2
    have ha : 0<a := by dsimp [a]; omega
    have he := twoBoundary (a:=a) ha (by dsimp [a]; omega)
    have h₁ : (m-3)/2=a+1 := by dsimp [a]; omega
    simp only [Expr.literal,literal_parts,List.flatMap_map,literal_slab,literal_tiltSlab,Function.comp_def,h₁]
    simpa [deltaFirst,deltaLast,mode,three,show m≤r+2 by omega,show m-r=2 by omega,V,a] using he
  split
  · rename_i lim; subst r
    have mode : ¬m%4=1 := by omega
    let a := (m-3)/2
    have ha : 0<a := by dsimp [a]; omega
    have he := emptyBoundary (a:=a) ha
    have h₁ : (m-1)/2=a+1 := by dsimp [a]; omega
    simp only [Expr.literal,literal_parts,List.flatMap_map,literal_slab,Function.comp_def,h₁]
    simpa [deltaFirst,deltaLast,mode,three,V,a] using he
  · have mode : ¬r%4=1 := by omega
    let k := m-r
    let a := (r-3)/2
    have hk : 3≤k := by dsimp [k]; omega
    have he := ordinaryDescending (k:=k) (a:=a) hk (by dsimp [a]; omega) (by dsimp [a]; omega)
      (ih k (by dsimp [k]; omega)) (ih (k+1) (by dsimp [k]; omega))
    simp only [literal_parts,List.flatMap_append,List.flatMap_map,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      Function.comp_def,literal_tilt,Expr.literal,literal_slab]
    simpa [deltaFirst,deltaLast,mode,show ¬m≤r+2 by omega,Q,k,a,List.append_assoc] using he

end FibRun.Hamilton
