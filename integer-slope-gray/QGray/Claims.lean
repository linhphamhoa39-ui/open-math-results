import QGray.Basic

namespace QGray

structure Fixed (k : ℕ) : Prop where
  o1 : Route (.o 1) k (E k) (F k)
  z1 : Route (.z 1) k (E k) (F k)
  o0 : Route (.o 0) k (E k) (G k)
  z2g : Route (.z 2) k (F k) (G k)
  o3 : Route (.o 3) k (F k) (G k)
  z2de : Route (.z 2) k (E k) (D k)
  z2df : Route (.z 2) k (F k) (D k)
  o2h : Route (.o 2) k (E k) (H k)
  o5h : Route (.o 5) k (E k) (H k)
  o2t : Route (.o 2) k (E k) (T k)
  z3t : Route (.z 3) k (F k) (T k)

def Joint (k a : ℕ) := ∃ x,
  Route (.o (2*a)) k (E k) x ∧ Route (.o (2*a)) k (F k) x ∧
  Route (.z (a+2)) k (E k) x ∧ Route (.z (a+2)) k (F k) x

def Pair (k t : ℕ) := ∃ x,
  Route (.o (2*t)) k (E k) x ∧ Route (.o (2*t+3)) k (E k) x

structure Stage (k : ℕ) : Prop where
  fixed : Fixed k
  joint : ∀ a,2≤a→Joint k a
  pair : ∀ t,1≤t→Pair k t

end QGray
