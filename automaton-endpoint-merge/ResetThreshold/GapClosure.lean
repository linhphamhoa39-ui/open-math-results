import ResetThreshold.GapCertificate

namespace ResetThreshold.Gap

-- The nine types are the two ordinary arm directions of T and E, together with
-- A, U, D and the two end cases of the reflected lower corridor. Each branch
-- below chooses the reached corridor or proves that the remaining distance suffices.
set_option maxHeartbeats 3000000

private theorem closeAA {j k t x y a b d : ℤ} (hp : Domain j k t)
    (hx : Incoming j k t true x a) (hy : Incoming j k t true y b)
    (hc : 0≤y ∧ y<k ∧ x=2*k-1-y ∧ y+1≤d) : Good j k t a b (d+1) := by
  obtain ⟨hj,hk,ht,hj'⟩ := hp
  simp only [Incoming,if_true,if_false,Bool.false_eq_true] at hx hy
  rcases hx with hx | hx | hx | hx | hx | hx | hx
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · left; unfold Covered; left; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · by_cases split0 : j<4*(t-k)
      · by_cases split1 : t=2*k
        · by_cases split2 : b<k
          · left; unfold Covered; left; omega
          · right; left; unfold Covered; left; omega
        · by_cases split2 : b<k
          · left; unfold Covered; left; omega
          · right; left; unfold Covered; left; omega
      · by_cases split1 : t=2*k
        · by_cases split2 : b<k
          · left; unfold Covered; left; omega
          · right; left; unfold Covered; left; omega
        · by_cases split2 : b<k
          · left; unfold Covered; left; omega
          · right; left; unfold Covered; left; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · right; left; unfold Covered; right; right; left; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega

private theorem closeUA {j k t x y a b d : ℤ} (hp : Domain j k t)
    (hx : Incoming j k t true x a) (hy : Incoming j k t true y b)
    (hc : 1≤-y ∧ -y≤2*k-2 ∧ x=2*k-1+y ∧ -y≤d) : Good j k t a b (d+1) := by
  obtain ⟨hj,hk,ht,hj'⟩ := hp
  simp only [Incoming,if_true,if_false,Bool.false_eq_true] at hx hy
  rcases hx with hx | hx | hx | hx | hx | hx | hx
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · by_cases split0 : j<4*(t-k)
      · by_cases split1 : t=2*k
        · by_cases split2 : 0≤b
          · left; unfold Covered; left; omega
          · left; unfold Covered; right; left; omega
        · by_cases split2 : 0≤b
          · left; unfold Covered; left; omega
          · left; unfold Covered; right; left; omega
      · by_cases split1 : t=2*k
        · by_cases split2 : 0≤b
          · left; unfold Covered; left; omega
          · left; unfold Covered; right; left; omega
        · by_cases split2 : 0≤b
          · left; unfold Covered; left; omega
          · left; unfold Covered; right; left; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · left; unfold Covered; right; left; omega
    · exfalso; omega
    · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

private theorem closeTlowA {j k t x y a b d : ℤ} (hp : Domain j k t)
    (hx : Incoming j k t true x a) (hy : Incoming j k t true y b)
    (hc : 1≤x ∧ x<t ∧ y=-x ∧ x+1≤d) : Good j k t a b (d+1) := by
  obtain ⟨hj,hk,ht,hj'⟩ := hp
  simp only [Incoming,if_true,if_false,Bool.false_eq_true] at hx hy
  rcases hx with hx | hx | hx | hx | hx | hx | hx
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · left; unfold Covered; right; right; left; omega
    · left; unfold Covered; right; right; right; left; omega
    · exfalso; omega
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · left; unfold Covered; right; right; left; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · left; unfold Covered; right; right; right; right; right; left; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega

private theorem closeThighA {j k t x y a b d : ℤ} (hp : Domain j k t)
    (hx : Incoming j k t true x a) (hy : Incoming j k t true y b)
    (hc : t≤x ∧ x<2*t ∧ y=x+1-2*t ∧ x+1≤d) : Good j k t a b (d+1) := by
  obtain ⟨hj,hk,ht,hj'⟩ := hp
  simp only [Incoming,if_true,if_false,Bool.false_eq_true] at hx hy
  rcases hx with hx | hx | hx | hx | hx | hx | hx
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · left; unfold Covered; right; right; right; left; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · left; unfold Covered; right; right; right; right; left; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · left; unfold Covered; right; right; right; left; omega
    · left; unfold Covered; right; right; left; omega
    · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

private theorem closeDA {j k t x y a b d : ℤ} (hp : Domain j k t)
    (hx : Incoming j k t true x a) (hy : Incoming j k t true y b)
    (hc : 0≤y ∧ y<t ∧ x=2*t-1-y ∧ 2*t+y≤d) : Good j k t a b (d+1) := by
  obtain ⟨hj,hk,ht,hj'⟩ := hp
  simp only [Incoming,if_true,if_false,Bool.false_eq_true] at hx hy
  rcases hx with hx | hx | hx | hx | hx | hx | hx
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · left; unfold Covered; right; right; right; right; left; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · by_cases split0 : j<4*(t-k)
      · right; right; unfold answer; split_ifs <;> constructor <;> omega
      · left; unfold Covered; right; right; right; right; right; right; right; left; omega
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · by_cases split0 : j<4*(t-k)
      · by_cases split1 : t=2*k
        · left; unfold Covered; right; right; right; right; left; omega
        · by_cases split2 : b<t
          · left; unfold Covered; right; right; right; right; left; omega
          · right; right; unfold answer; split_ifs <;> constructor <;> omega
      · by_cases split1 : t=2*k
        · left; unfold Covered; right; right; right; right; left; omega
        · by_cases split2 : b<t
          · left; unfold Covered; right; right; right; right; left; omega
          · right; right; unfold answer; split_ifs <;> constructor <;> omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

private theorem closeHA {j k t x y a b d : ℤ} (hp : Domain j k t)
    (hx : Incoming j k t true x a) (hy : Incoming j k t true y b)
    (hc : 1≤-x ∧ -x<k ∧ y=1-2*k-x ∧ 2*k-x≤d) : Good j k t a b (d+1) := by
  obtain ⟨hj,hk,ht,hj'⟩ := hp
  simp only [Incoming,if_true,if_false,Bool.false_eq_true] at hx hy
  rcases hx with hx | hx | hx | hx | hx | hx | hx
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · by_cases split0 : j<4*(t-k)
      · by_cases split1 : t=2*k
        · by_cases split2 : 1≤-a
          · left; unfold Covered; right; right; right; right; right; left; omega
          · left; unfold Covered; right; right; right; right; right; right; left; omega
        · by_cases split2 : 1≤-a
          · left; unfold Covered; right; right; right; right; right; left; omega
          · left; unfold Covered; right; right; right; right; right; right; left; omega
      · by_cases split1 : t=2*k
        · by_cases split2 : 1≤-a
          · left; unfold Covered; right; right; right; right; right; left; omega
          · left; unfold Covered; right; right; right; right; right; right; left; omega
        · by_cases split2 : 1≤-a
          · left; unfold Covered; right; right; right; right; right; left; omega
          · left; unfold Covered; right; right; right; right; right; right; left; omega
    · exfalso; omega
    · exfalso; omega
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · by_cases split0 : j<4*(t-k)
      · by_cases split1 : t=2*k
        · by_cases split2 : -a<k
          · left; unfold Covered; right; right; right; right; right; left; omega
          · right; right; unfold answer; split_ifs <;> constructor <;> omega
        · by_cases split2 : -a<k
          · left; unfold Covered; right; right; right; right; right; left; omega
          · right; right; unfold answer; split_ifs <;> constructor <;> omega
      · by_cases split1 : t=2*k
        · by_cases split2 : -a<k
          · left; unfold Covered; right; right; right; right; right; left; omega
          · right; left; unfold Covered; right; right; right; right; right; left; omega
        · by_cases split2 : -a<k
          · left; unfold Covered; right; right; right; right; right; left; omega
          · right; left; unfold Covered; right; right; right; right; right; left; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · exfalso; omega
  · exfalso; omega

private theorem closeH0A {j k t x y a b d : ℤ} (hp : Domain j k t)
    (hx : Incoming j k t true x a) (hy : Incoming j k t true y b)
    (hc : x=0 ∧ y=1-2*k ∧ 2*k+2≤d) : Good j k t a b (d+1) := by
  obtain ⟨hj,hk,ht,hj'⟩ := hp
  simp only [Incoming,if_true,if_false,Bool.false_eq_true] at hx hy
  rcases hx with hx | hx | hx | hx | hx | hx | hx
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · left; unfold Covered; right; left; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

private theorem closeElowA {j k t x y a b d : ℤ} (hp : Domain j k t)
    (hx : Incoming j k t true x a) (hy : Incoming j k t true y b)
    (hc : 4*(t-k)≤j ∧ 0≤x-(2*(t-k)+1) ∧ x-(2*(t-k)+1)≤t-2 ∧ y=-(x-(2*(t-k)+1)+1) ∧ 2*t+2*k+(x-(2*(t-k)+1))≤d) : Good j k t a b (d+1) := by
  obtain ⟨hj,hk,ht,hj'⟩ := hp
  simp only [Incoming,if_true,if_false,Bool.false_eq_true] at hx hy
  rcases hx with hx | hx | hx | hx | hx | hx | hx
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · left; unfold Covered; right; right; right; right; right; right; right; left; omega
    · left; unfold Covered; right; right; right; right; right; right; right; right; omega
    · exfalso; omega
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · right; right; unfold answer; split_ifs <;> constructor <;> omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

private theorem closeEhighA {j k t x y a b d : ℤ} (hp : Domain j k t)
    (hx : Incoming j k t true x a) (hy : Incoming j k t true y b)
    (hc : 4*(t-k)≤j ∧ t-1≤x-(2*(t-k)+1) ∧ x-(2*(t-k)+1)≤2*t-2 ∧ y=x-(2*(t-k)+1)-(2*t-2) ∧ 2*t+2*k+(x-(2*(t-k)+1))≤d) : Good j k t a b (d+1) := by
  obtain ⟨hj,hk,ht,hj'⟩ := hp
  simp only [Incoming,if_true,if_false,Bool.false_eq_true] at hx hy
  rcases hx with hx | hx | hx | hx | hx | hx | hx
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · left; unfold Covered; right; right; right; right; right; right; right; right; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · right; right; unfold answer; split_ifs <;> constructor <;> omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · right; right; unfold answer; split_ifs <;> constructor <;> omega
    · right; right; unfold answer; split_ifs <;> constructor <;> omega
    · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

private theorem closeAB {j k t x y a b d : ℤ} (hp : Domain j k t)
    (hx : Incoming j k t false x a) (hy : Incoming j k t false y b)
    (hc : 0≤y ∧ y<k ∧ x=2*k-1-y ∧ y+1≤d) : Good j k t a b (d+1) := by
  obtain ⟨hj,hk,ht,hj'⟩ := hp
  simp only [Incoming,if_true,if_false,Bool.false_eq_true] at hx hy
  rcases hx with hx | hx | hx | hx | hx | hx | hx
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · by_cases split0 : j<4*(t-k)
      · by_cases split1 : t=2*k
        · by_cases split2 : b<k
          · left; unfold Covered; left; omega
          · right; left; unfold Covered; left; omega
        · by_cases split2 : b<k
          · left; unfold Covered; left; omega
          · right; left; unfold Covered; left; omega
      · by_cases split1 : t=2*k
        · by_cases split2 : b<k
          · left; unfold Covered; left; omega
          · right; left; unfold Covered; left; omega
        · by_cases split2 : b<k
          · left; unfold Covered; left; omega
          · right; left; unfold Covered; left; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · left; unfold Covered; left; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

private theorem closeUB {j k t x y a b d : ℤ} (hp : Domain j k t)
    (hx : Incoming j k t false x a) (hy : Incoming j k t false y b)
    (hc : 1≤-y ∧ -y≤2*k-2 ∧ x=2*k-1+y ∧ -y≤d) : Good j k t a b (d+1) := by
  obtain ⟨hj,hk,ht,hj'⟩ := hp
  simp only [Incoming,if_true,if_false,Bool.false_eq_true] at hx hy
  rcases hx with hx | hx | hx | hx | hx | hx | hx
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · left; unfold Covered; right; left; omega
    · exfalso; omega
    · exfalso; omega
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · left; unfold Covered; right; left; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

private theorem closeTlowB {j k t x y a b d : ℤ} (hp : Domain j k t)
    (hx : Incoming j k t false x a) (hy : Incoming j k t false y b)
    (hc : 1≤x ∧ x<t ∧ y=-x ∧ x+1≤d) : Good j k t a b (d+1) := by
  obtain ⟨hj,hk,ht,hj'⟩ := hp
  simp only [Incoming,if_true,if_false,Bool.false_eq_true] at hx hy
  rcases hx with hx | hx | hx | hx | hx | hx | hx
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · left; unfold Covered; right; right; left; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · left; unfold Covered; right; right; left; omega
    · left; unfold Covered; right; right; right; left; omega
    · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · left; unfold Covered; right; right; right; right; right; right; left; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega

private theorem closeThighB {j k t x y a b d : ℤ} (hp : Domain j k t)
    (hx : Incoming j k t false x a) (hy : Incoming j k t false y b)
    (hc : t≤x ∧ x<2*t ∧ y=x+1-2*t ∧ x+1≤d) : Good j k t a b (d+1) := by
  obtain ⟨hj,hk,ht,hj'⟩ := hp
  simp only [Incoming,if_true,if_false,Bool.false_eq_true] at hx hy
  rcases hx with hx | hx | hx | hx | hx | hx | hx
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · left; unfold Covered; right; right; right; left; omega
    · left; unfold Covered; right; right; left; omega
    · exfalso; omega
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · left; unfold Covered; right; right; right; left; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · left; unfold Covered; right; right; right; right; right; right; left; omega
    · exfalso; omega

private theorem closeDB {j k t x y a b d : ℤ} (hp : Domain j k t)
    (hx : Incoming j k t false x a) (hy : Incoming j k t false y b)
    (hc : 0≤y ∧ y<t ∧ x=2*t-1-y ∧ 2*t+y≤d) : Good j k t a b (d+1) := by
  obtain ⟨hj,hk,ht,hj'⟩ := hp
  simp only [Incoming,if_true,if_false,Bool.false_eq_true] at hx hy
  rcases hx with hx | hx | hx | hx | hx | hx | hx
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · by_cases split0 : j<4*(t-k)
      · by_cases split1 : t=2*k
        · by_cases split2 : b<t
          · left; unfold Covered; right; right; right; right; left; omega
          · right; right; unfold answer; split_ifs <;> constructor <;> omega
        · by_cases split2 : b<t
          · left; unfold Covered; right; right; right; right; left; omega
          · right; right; unfold answer; split_ifs <;> constructor <;> omega
      · by_cases split1 : t=2*k
        · by_cases split2 : b<t
          · left; unfold Covered; right; right; right; right; left; omega
          · right; right; unfold answer; split_ifs <;> constructor <;> omega
        · by_cases split2 : b<t
          · left; unfold Covered; right; right; right; right; left; omega
          · right; right; unfold answer; split_ifs <;> constructor <;> omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · left; unfold Covered; right; right; right; right; left; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · right; right; unfold answer; split_ifs <;> constructor <;> omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · right; right; unfold answer; split_ifs <;> constructor <;> omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega

private theorem closeHB {j k t x y a b d : ℤ} (hp : Domain j k t)
    (hx : Incoming j k t false x a) (hy : Incoming j k t false y b)
    (hc : 1≤-x ∧ -x<k ∧ y=1-2*k-x ∧ 2*k-x≤d) : Good j k t a b (d+1) := by
  obtain ⟨hj,hk,ht,hj'⟩ := hp
  simp only [Incoming,if_true,if_false,Bool.false_eq_true] at hx hy
  rcases hx with hx | hx | hx | hx | hx | hx | hx
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · left; unfold Covered; right; right; right; right; right; left; omega
    · exfalso; omega
    · exfalso; omega
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · by_cases split0 : j<4*(t-k)
      · by_cases split1 : t=2*k
        · by_cases split2 : -a<k
          · left; unfold Covered; right; right; right; right; right; left; omega
          · right; right; unfold answer; split_ifs <;> constructor <;> omega
        · by_cases split2 : -a<k
          · left; unfold Covered; right; right; right; right; right; left; omega
          · right; right; unfold answer; split_ifs <;> constructor <;> omega
      · by_cases split1 : t=2*k
        · by_cases split2 : -a<k
          · left; unfold Covered; right; right; right; right; right; left; omega
          · right; left; unfold Covered; right; right; right; right; right; left; omega
        · by_cases split2 : -a<k
          · left; unfold Covered; right; right; right; right; right; left; omega
          · right; left; unfold Covered; right; right; right; right; right; left; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · exfalso; omega
  · exfalso; omega

private theorem closeH0B {j k t x y a b d : ℤ} (hp : Domain j k t)
    (hx : Incoming j k t false x a) (hy : Incoming j k t false y b)
    (hc : x=0 ∧ y=1-2*k ∧ 2*k+2≤d) : Good j k t a b (d+1) := by
  obtain ⟨hj,hk,ht,hj'⟩ := hp
  simp only [Incoming,if_true,if_false,Bool.false_eq_true] at hx hy
  rcases hx with hx | hx | hx | hx | hx | hx | hx
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

private theorem closeElowB {j k t x y a b d : ℤ} (hp : Domain j k t)
    (hx : Incoming j k t false x a) (hy : Incoming j k t false y b)
    (hc : 4*(t-k)≤j ∧ 0≤x-(2*(t-k)+1) ∧ x-(2*(t-k)+1)≤t-2 ∧ y=-(x-(2*(t-k)+1)+1) ∧ 2*t+2*k+(x-(2*(t-k)+1))≤d) : Good j k t a b (d+1) := by
  obtain ⟨hj,hk,ht,hj'⟩ := hp
  simp only [Incoming,if_true,if_false,Bool.false_eq_true] at hx hy
  rcases hx with hx | hx | hx | hx | hx | hx | hx
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · right; right; unfold answer; split_ifs <;> constructor <;> omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · left; unfold Covered; right; right; right; right; right; right; right; left; omega
    · left; unfold Covered; right; right; right; right; right; right; right; right; omega
    · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

private theorem closeEhighB {j k t x y a b d : ℤ} (hp : Domain j k t)
    (hx : Incoming j k t false x a) (hy : Incoming j k t false y b)
    (hc : 4*(t-k)≤j ∧ t-1≤x-(2*(t-k)+1) ∧ x-(2*(t-k)+1)≤2*t-2 ∧ y=x-(2*(t-k)+1)-(2*t-2) ∧ 2*t+2*k+(x-(2*(t-k)+1))≤d) : Good j k t a b (d+1) := by
  obtain ⟨hj,hk,ht,hj'⟩ := hp
  simp only [Incoming,if_true,if_false,Bool.false_eq_true] at hx hy
  rcases hx with hx | hx | hx | hx | hx | hx | hx
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · right; right; unfold answer; split_ifs <;> constructor <;> omega
    · right; right; unfold answer; split_ifs <;> constructor <;> omega
    · exfalso; omega
  · rcases hy with hy | hy | hy | hy | hy | hy | hy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · left; unfold Covered; right; right; right; right; right; right; right; right; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
theorem closure {j k t x y a b d : ℤ} (hp : Domain j k t)
    (c : Bool) (hx : Incoming j k t c x a) (hy : Incoming j k t c y b)
    (hc : Covered j k t x y d) : Good j k t a b (d+1) := by
  cases c <;> (rcases hc with h|h|h|h|h|h|h|h|h)
  · exact closeAB hp hx hy h
  · exact closeUB hp hx hy h
  · exact closeTlowB hp hx hy h
  · exact closeThighB hp hx hy h
  · exact closeDB hp hx hy h
  · exact closeHB hp hx hy h
  · exact closeH0B hp hx hy h
  · exact closeElowB hp hx hy h
  · exact closeEhighB hp hx hy h
  · exact closeAA hp hx hy h
  · exact closeUA hp hx hy h
  · exact closeTlowA hp hx hy h
  · exact closeThighA hp hx hy h
  · exact closeDA hp hx hy h
  · exact closeHA hp hx hy h
  · exact closeH0A hp hx hy h
  · exact closeElowA hp hx hy h
  · exact closeEhighA hp hx hy h

end ResetThreshold.Gap
