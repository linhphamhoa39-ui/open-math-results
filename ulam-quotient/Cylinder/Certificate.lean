import Cylinder.Compute

namespace Cylinder

/-- Residues in degrees 0 through 106. Every row is checked against its entire prefix. -/
private def certificate : List (List Nat) := [
  [], [0, 1], [1], [1, 2], [1, 3], [1, 4], [1, 3, 5], [1, 6],
  [1, 3, 5, 7], [1, 8], [1, 3, 5, 7, 9], [0, 1], [3, 5, 7, 9], [], [1, 3, 5, 7, 9], [],
  [1, 5, 7, 9], [], [1, 7, 9], [], [1, 9], [], [1], [],
  [], [1, 4], [1, 5], [], [3, 5], [1, 8], [1, 9], [],
  [3, 5, 7, 9], [], [], [], [1, 5, 7, 9], [], [], [],
  [1, 9], [], [], [], [], [], [], [1, 6],
  [1, 7], [1, 8], [1, 3, 5, 7, 9], [], [3, 5, 7, 9], [], [], [],
  [], [], [1, 7], [], [1, 9], [], [], [],
  [], [], [], [], [], [1, 8], [1, 9], [],
  [3, 5, 7, 9], [], [], [], [], [], [], [],
  [1, 9], [], [], [], [], [], [], [],
  [], [], [], [0, 1], [], [1, 2], [5, 7, 9], [1, 4],
  [7, 9], [], [1, 7], [], [1, 3, 7, 9], [], [3, 5, 7, 9], [],
  [1, 3, 5, 9], [], [1, 5]]

private abbrev checked := checkRow 10 certificate

/- Small kernel checks keep peak memory bounded during independent replay. -/
private theorem rows0 : (List.range' 0 8).all checked = true := by decide +kernel
private theorem rows8 : (List.range' 8 8).all checked = true := by decide +kernel
private theorem rows16 : (List.range' 16 8).all checked = true := by decide +kernel
private theorem rows24 : (List.range' 24 8).all checked = true := by decide +kernel
private theorem rows32 : (List.range' 32 8).all checked = true := by decide +kernel
private theorem rows40 : (List.range' 40 8).all checked = true := by decide +kernel
private theorem rows48 : (List.range' 48 8).all checked = true := by decide +kernel
private theorem rows56 : (List.range' 56 8).all checked = true := by decide +kernel
private theorem rows64 : (List.range' 64 8).all checked = true := by decide +kernel
private theorem rows72 : (List.range' 72 8).all checked = true := by decide +kernel
private theorem rows80 : (List.range' 80 8).all checked = true := by decide +kernel
private theorem rows88 : (List.range' 88 8).all checked = true := by decide +kernel
private theorem rows96 : (List.range' 96 8).all checked = true := by decide +kernel
private theorem rows104 : (List.range' 104 3).all checked = true := by decide +kernel

private theorem certificate_valid (d : Nat) (hd : d < certificate.length) : checked d = true := by
  have h : d ∈ List.range 107 := List.mem_range.mpr hd
  have split : List.range 107 =
    List.range' 0 8 ++
    List.range' 8 8 ++
    List.range' 16 8 ++
    List.range' 24 8 ++
    List.range' 32 8 ++
    List.range' 40 8 ++
    List.range' 48 8 ++
    List.range' 56 8 ++
    List.range' 64 8 ++
    List.range' 72 8 ++
    List.range' 80 8 ++
    List.range' 88 8 ++
    List.range' 96 8 ++
    List.range' 104 3 := by decide
  have allRows : (List.range 107).all checked = true := by
    rw [split]
    simp only [List.all_append, rows0, rows8, rows16, rows24, rows32, rows40, rows48, rows56,
      rows64, rows72, rows80, rows88, rows96, rows104, Bool.true_and]
  exact List.all_eq_true.mp allRows d h

private theorem mem_certificate {d r : Nat} (hd : d < 107) :
    IsUlam 10 d r ↔ r ∈ readRow certificate d := mem_checkedRow certificate_valid hd

theorem member_11_1 : IsUlam 10 11 1 := (mem_certificate (by decide)).mpr (by decide)
theorem member_26_5 : IsUlam 10 26 5 := (mem_certificate (by decide)).mpr (by decide)
theorem member_91_1 : IsUlam 10 91 1 := (mem_certificate (by decide)).mpr (by decide)
theorem member_106_5 : IsUlam 10 106 5 := (mem_certificate (by decide)).mpr (by decide)

theorem first_rep : Rep 10 117 6 ((11, 1), (106, 5)) := by
  exact ⟨by decide, by decide, rfl, by decide, rfl, member_11_1, member_106_5⟩

theorem second_rep : Rep 10 117 6 ((26, 5), (91, 1)) := by
  exact ⟨by decide, by decide, rfl, by decide, rfl, member_26_5, member_91_1⟩

/-- Two different unordered representations exclude this point. -/
theorem counterexample : ¬ IsUlam 10 117 6 := by
  intro h
  rcases ((isUlam_iff ..).mp h).2 with ⟨hs, _⟩ | ⟨p, _, hu⟩
  · omega
  · have e := (hu _ first_rep).trans (hu _ second_rep).symm
    exact (by decide : ((11, 1), (106, 5)) ≠ ((26, 5), (91, 1))) e

end Cylinder
