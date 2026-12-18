import QGray.Rows

namespace QGray

theorem family_o_cap (k c d : ℕ) (hc : 2*k≤c) (hd : 2*k≤d) : family (.o c) k=family (.o d) k := by
  induction k generalizing c d with
  | zero => rfl
  | succ k ih =>
    simp only [family,o_children _ (by omega : 2≤c),o_children _ (by omega : 2≤d),
      List.flatMap_cons,List.flatMap_nil,List.append_nil,
      ih (c-2) (d-2) (by omega) (by omega)]

theorem family_z_cap (k a b : ℕ) (ha : k<a) (hb : k<b) : family (.z a) k=family (.z b) k := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    simp only [family,z_children _ (by omega : 2≤a),z_children _ (by omega : 2≤b),
      List.flatMap_cons,List.flatMap_nil,List.append_nil,
      ih (a+2) (b+2) (by omega) (by omega),
      family_o_cap k (2*a) (2*b) (by omega) (by omega),
      family_o_cap k (2*a-3) (2*b-3) (by omega) (by omega)]

end QGray
