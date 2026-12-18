import Cylinder.Mixed

namespace Cylinder

/-- At every exponent, the proposed list contradicts uniqueness at a forced point. -/
theorem refuted_at_every_exponent {e : Nat} (he : 3 ≤ e) : ¬ LatticeConjecture e := by
  intro claim
  have H := (latticeConjecture_iff e).mp claim
  let n := 2^e+2
  let P := (2^e+1)*n
  have hpow : 8 ≤ 2^e := Nat.pow_le_pow_right (n:=2) (by decide) he
  have hn : 10 ≤ n := by dsimp [n]; omega
  have heven : n%2=0 := by cases e <;> simp_all [n,Nat.pow_succ]
  have hP : 8*n ≤ P := Nat.mul_le_mul_right n (by omega)
  have hPeven : P%2=0 := by simp [P,Nat.mul_mod,heven]
  have useSplit {D : Nat} (hd : D%2=0) (hs : ∃ j, MixedSplit e D 5 j ∧
      ∀ i, MixedSplit e D 5 i → i=j) : IsUlam n D 5 :=
    forced_odd_pair (by omega : 5<n) heven hd H hs
  have small : IsUlam n (2*n+6) 5 := useSplit (by omega) (split_small he)
  have large : IsUlam n (P+n+6) 5 := useSplit (by omega) (split_large he)
  have bn : IsUlam n (n+1) 1 := (listed_members heven H (listed_axis_n he)).2
  have bp : IsUlam n (P+1) 1 := (listed_members heven H (listed_axis_period he)).2
  have target := (listed_members heven H (listed_target he)).1
  change IsUlam n (P+2*n+6+1) ((P+2*n+6)%n) at target
  have hr : (P+2*n+6)%n=6 := by simp [P, Nat.add_mod, Nat.mod_eq_of_lt (show 6<n by omega)]
  rw [hr] at target
  let d := P+2*n+7
  have rep₁ : Rep n d 6 ((n+1,1),(P+n+6,5)) := by
    refine ⟨?_,?_,?_,Or.inl ?_,?_,bn,large⟩ <;> dsimp [d] <;> first | omega | exact Nat.mod_eq_of_lt (by omega)
  have rep₂ : Rep n d 6 ((2*n+6,5),(P+1,1)) := by
    refine ⟨?_,?_,?_,Or.inl ?_,?_,small,bp⟩ <;> dsimp [d] <;> first | omega | exact Nat.mod_eq_of_lt (by omega)
  rcases ((isUlam_iff n d 6).mp target).2 with ⟨h,_⟩ | ⟨_,_,hu⟩
  · dsimp [d] at h; omega
  · have bad := (hu _ rep₁).trans (hu _ rep₂).symm
    exact (by decide : (1:Nat)≠5) (congrArg (fun p : Point × Point => p.1.2) bad)

end Cylinder
