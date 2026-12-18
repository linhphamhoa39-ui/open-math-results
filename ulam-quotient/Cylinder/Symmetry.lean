import Cylinder.Compute

namespace Cylinder

/-- Each member is the image of a nonempty sum of generators. -/
theorem isUlam_reachable {n d r : Nat} (h : IsUlam n d r) : 0 < d ∧ r < n ∧ r ≤ d := by
  induction d using Nat.strongRecOn generalizing r with
  | ind d ih =>
    obtain ⟨hr, hs | ⟨p, hp, _⟩⟩ := (isUlam_iff ..).mp h
    · obtain ⟨rfl, rfl | rfl⟩ := hs
      · omega
      · exact ⟨by decide, hr, Nat.mod_le ..⟩
    · obtain ⟨ha, hb, hab, _, hmod, hu, hv⟩ := hp
      have hu' := ih _ ha hu
      have hv' := ih _ hb hv
      have hm := Nat.mod_le (p.1.2 + p.2.2) n
      omega

private def reflectPt (n : Nat) (p : Point) : Point := (p.1, (p.1 - p.2) % n)

private theorem complement_mod (n x y : Nat) : (x + y - x % n) % n = y % n := by
  have h := Nat.mod_add_div x n
  rw [show x+y-x%n=n*(x/n)+y by omega, Nat.mul_add_mod]

private theorem reflect_twice {n : Nat} {p : Point} (hr : p.2 < n) (hle : p.2 ≤ p.1) :
    reflectPt n (reflectPt n p) = p := by
  rcases p with ⟨d,r⟩
  refine Prod.ext (by rfl) ?_
  change (d - (d-r)%n)%n = r
  have h := complement_mod n (d-r) r
  simpa [Nat.sub_add_cancel hle, Nat.mod_eq_of_lt hr] using h

private theorem before_trichotomy (p q : Point) : Before p q ∨ p = q ∨ Before q p := by
  cases p; cases q
  simp only [Before, Prod.mk.injEq]
  omega

theorem before_asymm {p q : Point} (h : Before p q) : ¬ Before q p := by
  unfold Before at *
  omega

/-- Put a pair of points in the canonical lexicographic order. -/
def order (p q : Point) : Point × Point :=
  if Before p q then (p,q) else (q,p)

private theorem order_comm (p q : Point) : order p q = order q p := by
  rcases before_trichotomy p q with h | rfl | h
  · simp [order, h, before_asymm h]
  · rfl
  · simp [order, h, before_asymm h]

private def reflectPair (n : Nat) (p : Point × Point) : Point × Point :=
  order (reflectPt n p.1) (reflectPt n p.2)

private theorem reflect_order (n : Nat) (p q : Point) :
    reflectPair n (order p q) = order (reflectPt n p) (reflectPt n q) := by
  by_cases h : Before p q
  · simp [order, h, reflectPair]
  · simp only [order, if_neg h, reflectPair]
    exact order_comm .. 

private theorem reflectPair_twice {n d r : Nat} {p : Point × Point} (hp : Rep n d r p) :
    reflectPair n (reflectPair n p) = p := by
  obtain ⟨_, _, _, hb, _, hu, hv⟩ := hp
  obtain ⟨_, hi, hia⟩ := isUlam_reachable hu
  obtain ⟨_, hj, hjb⟩ := isUlam_reachable hv
  change reflectPair n (order _ _) = _
  rw [reflect_order, reflect_twice hi hia, reflect_twice hj hjb]
  simp [order, hb]

/-- Form the unordered representation corresponding to two distinct members. -/
theorem rep_order {n d r : Nat} {a b : Point}
    (ha : a.1 < d) (hb : b.1 < d) (hd : a.1 + b.1 = d)
    (hs : (a.2 + b.2) % n = r) (hne : a ≠ b)
    (hu : IsUlam n a.1 a.2) (hv : IsUlam n b.1 b.2) : Rep n d r (order a b) := by
  rcases before_trichotomy a b with h | e | h
  · rw [order, if_pos h]
    exact ⟨ha, hb, hd, h, hs, hu, hv⟩
  · exact (hne e).elim
  · rw [order, if_neg (before_asymm h)]
    exact ⟨hb, ha, Nat.add_comm .. ▸ hd, h, Nat.add_comm b.2 a.2 ▸ hs, hv, hu⟩

private theorem reflected_rep {n d r : Nat} {p : Point × Point} (hp : Rep n d r p)
    (ih : ∀ k < d, ∀ s, IsUlam n k s → IsUlam n k ((k-s)%n)) :
    Rep n d ((d-r)%n) (reflectPair n p) := by
  obtain ⟨ha,hb,hd,hlt,hs,hu,hv⟩ := hp
  obtain ⟨_,hi,hia⟩ := isUlam_reachable hu
  obtain ⟨_,hj,hjb⟩ := isUlam_reachable hv
  apply rep_order (a := reflectPt n p.1) (b := reflectPt n p.2) ha hb hd _ _ (ih _ ha _ hu) (ih _ hb _ hv)
  · change ((p.1.1-p.1.2)%n+(p.2.1-p.2.2)%n)%n=(d-r)%n
    rw [Nat.add_mod_mod, Nat.mod_add_mod, ← hs]
    have e : d = (p.1.2+p.2.2) + ((p.1.1-p.1.2)+(p.2.1-p.2.2)) := by omega
    rw [e, complement_mod]
  · intro he
    have e := congrArg (reflectPt n) he
    rw [reflect_twice hi hia, reflect_twice hj hjb] at e
    exact before_asymm hlt (e ▸ hlt)

private theorem reflect_mem {n : Nat} (hn : 1 < n) {d r : Nat} (h : IsUlam n d r) :
    IsUlam n d ((d-r)%n) := by
  induction d using Nat.strongRecOn generalizing r with
  | ind d ih =>
    obtain ⟨_, hr, hle⟩ := isUlam_reachable h
    refine (isUlam_iff ..).mpr ⟨Nat.mod_lt _ (by omega), ?_⟩
    rcases ((isUlam_iff ..).mp h).2 with ⟨rfl, rfl | rfl⟩ | ⟨p, hp, unique⟩
    · exact Or.inl ⟨rfl, Or.inr rfl⟩
    · simp [Nat.mod_eq_of_lt hn]
    · have ih' : ∀ k < d, ∀ s, IsUlam n k s → IsUlam n k ((k-s)%n) := fun k hk s => ih k hk
      refine Or.inr ⟨reflectPair n p, reflected_rep hp ih', ?_⟩
      intro q hq
      have hq' := reflected_rep hq ih'
      have inv := congrArg Prod.snd (reflect_twice (p:=(d,r)) hr hle)
      change (d-(d-r)%n)%n = r at inv
      rw [inv] at hq'
      have eq := congrArg (reflectPair n) (unique _ hq')
      rwa [reflectPair_twice hq] at eq

/-- Interchanging the generators preserves the Ulam set. -/
theorem isUlam_swap {n : Nat} (hn : 1 < n) (x y : Nat) :
    IsUlam n (x+y) (x%n) ↔ IsUlam n (x+y) (y%n) := by
  constructor
  · intro h
    simpa only [complement_mod] using reflect_mem hn h
  · intro h
    have h' : IsUlam n (y+x) (y%n) := Nat.add_comm x y ▸ h
    have hs := reflect_mem hn h'
    rw [complement_mod, Nat.add_comm y x] at hs
    exact hs

end Cylinder
