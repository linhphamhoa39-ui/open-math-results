import QUniform.Tracks.Data.Shapes

namespace QUniform.Tracks.Data

theorem r576 {n xs ys} (l : Cover (terminal n) s72 xs) (r : Cover (terminal n) s206 ys) :
    Cover (terminal (n+1)) s121 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[2]) l r (by decide)

theorem r577 {n xs ys} (l : Cover (terminal n) s89 xs) (r : Cover (terminal n) s155 ys) :
    Cover (terminal (n+1)) s37 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,2]) l r (by decide)

theorem r578 {n xs ys} (l : Cover (terminal n) s94 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s142 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,3,5]) l r (by decide)

theorem r579 {n xs ys} (l : Cover (terminal n) s99 xs) (r : Cover (terminal n) s67 ys) :
    Cover (terminal (n+1)) s126 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r580 {n xs ys} (l : Cover (terminal n) s49 xs) (r : Cover (terminal n) s60 ys) :
    Cover (terminal (n+1)) s68 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,2]) l r (by decide)

theorem r581 {n xs ys} (l : Cover (terminal n) s77 xs) (r : Cover (terminal n) s117 ys) :
    Cover (terminal (n+1)) s124 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r582 {n xs ys} (l : Cover (terminal n) s28 xs) (r : Cover (terminal n) s56 ys) :
    Cover (terminal (n+1)) s131 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,6,5]) l r (by decide)

theorem r583 {n xs ys} (l : Cover (terminal n) s66 xs) (r : Cover (terminal n) s80 ys) :
    Cover (terminal (n+1)) s131 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,6,5]) l r (by decide)

theorem r584 {n xs ys} (l : Cover (terminal n) s36 xs) (r : Cover (terminal n) s109 ys) :
    Cover (terminal (n+1)) s131 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,6,5]) l r (by decide)

theorem r585 {n xs ys} (l : Cover (terminal n) s82 xs) (r : Cover (terminal n) s64 ys) :
    Cover (terminal (n+1)) s131 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,6,5]) l r (by decide)

theorem r586 {n xs ys} (l : Cover (terminal n) s193 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s171 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r587 {n xs ys} (l : Cover (terminal n) s42 xs) (r : Cover (terminal n) s67 ys) :
    Cover (terminal (n+1)) s34 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,5]) l r (by decide)

theorem r588 {n xs ys} (l : Cover (terminal n) s49 xs) (r : Cover (terminal n) s178 ys) :
    Cover (terminal (n+1)) s54 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,2]) l r (by decide)

theorem r589 {n xs ys} (l : Cover (terminal n) s68 xs) (r : Cover (terminal n) s101 ys) :
    Cover (terminal (n+1)) s50 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,6,5]) l r (by decide)

theorem r590 {n xs ys} (l : Cover (terminal n) s27 xs) (r : Cover (terminal n) s57 ys) :
    Cover (terminal (n+1)) s50 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,2]) l r (by decide)

theorem r591 {n xs ys} (l : Cover (terminal n) s101 xs) (r : Cover (terminal n) s68 ys) :
    Cover (terminal (n+1)) s50 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,2]) l r (by decide)

theorem r592 {n xs ys} (l : Cover (terminal n) s54 xs) (r : Cover (terminal n) s121 ys) :
    Cover (terminal (n+1)) s52 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r593 {n xs ys} (l : Cover (terminal n) s87 xs) (r : Cover (terminal n) s121 ys) :
    Cover (terminal (n+1)) s204 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,2]) l r (by decide)

theorem r594 {n xs ys} (l : Cover (terminal n) s34 xs) (r : Cover (terminal n) s123 ys) :
    Cover (terminal (n+1)) s115 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r595 {n xs ys} (l : Cover (terminal n) s33 xs) (r : Cover (terminal n) s108 ys) :
    Cover (terminal (n+1)) s115 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r596 {n xs ys} (l : Cover (terminal n) s178 xs) (r : Cover (terminal n) s178 ys) :
    Cover (terminal (n+1)) s201 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,2]) l r (by decide)

theorem r597 {n xs ys} (l : Cover (terminal n) s64 xs) (r : Cover (terminal n) s100 ys) :
    Cover (terminal (n+1)) s69 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,2]) l r (by decide)

theorem r598 {n xs ys} (l : Cover (terminal n) s58 xs) (r : Cover (terminal n) s26 ys) :
    Cover (terminal (n+1)) s131 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,6,5]) l r (by decide)

theorem r599 {n xs ys} (l : Cover (terminal n) s27 xs) (r : Cover (terminal n) s91 ys) :
    Cover (terminal (n+1)) s184 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,7,4,3,2,3,2,2]) l r (by decide)

theorem r600 {n xs ys} (l : Cover (terminal n) s189 xs) (r : Cover (terminal n) s206 ys) :
    Cover (terminal (n+1)) s184 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[2]) l r (by decide)

theorem r601 {n xs ys} (l : Cover (terminal n) s54 xs) (r : Cover (terminal n) s121 ys) :
    Cover (terminal (n+1)) s186 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,2]) l r (by decide)

theorem r602 {n xs ys} (l : Cover (terminal n) s46 xs) (r : Cover (terminal n) s78 ys) :
    Cover (terminal (n+1)) s139 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,6,5]) l r (by decide)

theorem r603 {n xs ys} (l : Cover (terminal n) s64 xs) (r : Cover (terminal n) s82 ys) :
    Cover (terminal (n+1)) s139 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,6,5]) l r (by decide)

theorem r604 {n xs ys} (l : Cover (terminal n) s18 xs) (r : Cover (terminal n) s26 ys) :
    Cover (terminal (n+1)) s105 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,2]) l r (by decide)

theorem r605 {n xs ys} (l : Cover (terminal n) s72 xs) (r : Cover (terminal n) s80 ys) :
    Cover (terminal (n+1)) s105 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,2]) l r (by decide)

theorem r606 {n xs ys} (l : Cover (terminal n) s50 xs) (r : Cover (terminal n) s43 ys) :
    Cover (terminal (n+1)) s101 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r607 {n xs ys} (l : Cover (terminal n) s34 xs) (r : Cover (terminal n) s18 ys) :
    Cover (terminal (n+1)) s100 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2]) l r (by decide)

theorem r608 {n xs ys} (l : Cover (terminal n) s69 xs) (r : Cover (terminal n) s54 ys) :
    Cover (terminal (n+1)) s100 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2]) l r (by decide)

theorem r609 {n xs ys} (l : Cover (terminal n) s35 xs) (r : Cover (terminal n) s29 ys) :
    Cover (terminal (n+1)) s101 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r610 {n xs ys} (l : Cover (terminal n) s52 xs) (r : Cover (terminal n) s45 ys) :
    Cover (terminal (n+1)) s101 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r611 {n xs ys} (l : Cover (terminal n) s81 xs) (r : Cover (terminal n) s208 ys) :
    Cover (terminal (n+1)) s37 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,2]) l r (by decide)

theorem r612 {n xs ys} (l : Cover (terminal n) s66 xs) (r : Cover (terminal n) s189 ys) :
    Cover (terminal (n+1)) s47 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,6,5]) l r (by decide)

theorem r613 {n xs ys} (l : Cover (terminal n) s32 xs) (r : Cover (terminal n) s26 ys) :
    Cover (terminal (n+1)) s101 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r614 {n xs ys} (l : Cover (terminal n) s20 xs) (r : Cover (terminal n) s155 ys) :
    Cover (terminal (n+1)) s123 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2]) l r (by decide)

theorem r615 {n xs ys} (l : Cover (terminal n) s42 xs) (r : Cover (terminal n) s178 ys) :
    Cover (terminal (n+1)) s125 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2]) l r (by decide)

theorem r616 {n xs ys} (l : Cover (terminal n) s81 xs) (r : Cover (terminal n) s117 ys) :
    Cover (terminal (n+1)) s126 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r617 {n xs ys} (l : Cover (terminal n) s61 xs) (r : Cover (terminal n) s115 ys) :
    Cover (terminal (n+1)) s124 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r618 {n xs ys} (l : Cover (terminal n) s77 xs) (r : Cover (terminal n) s114 ys) :
    Cover (terminal (n+1)) s109 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,3,2,6,5]) l r (by decide)

theorem r619 {n xs ys} (l : Cover (terminal n) s104 xs) (r : Cover (terminal n) s82 ys) :
    Cover (terminal (n+1)) s68 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,6,5]) l r (by decide)

theorem r620 {n xs ys} (l : Cover (terminal n) s86 xs) (r : Cover (terminal n) s66 ys) :
    Cover (terminal (n+1)) s68 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,2]) l r (by decide)

theorem r621 {n xs ys} (l : Cover (terminal n) s94 xs) (r : Cover (terminal n) s0 ys) :
    Cover (terminal (n+1)) s55 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r622 {n xs ys} (l : Cover (terminal n) s111 xs) (r : Cover (terminal n) s106 ys) :
    Cover (terminal (n+1)) s89 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2]) l r (by decide)

theorem r623 {n xs ys} (l : Cover (terminal n) s144 xs) (r : Cover (terminal n) s162 ys) :
    Cover (terminal (n+1)) s148 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,3,2]) l r (by decide)

theorem r624 {n xs ys} (l : Cover (terminal n) s143 xs) (r : Cover (terminal n) s152 ys) :
    Cover (terminal (n+1)) s148 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,2]) l r (by decide)

theorem r625 {n xs ys} (l : Cover (terminal n) s60 xs) (r : Cover (terminal n) s67 ys) :
    Cover (terminal (n+1)) s92 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,5]) l r (by decide)

theorem r626 {n xs ys} (l : Cover (terminal n) s20 xs) (r : Cover (terminal n) s32 ys) :
    Cover (terminal (n+1)) s92 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,5]) l r (by decide)

theorem r627 {n xs ys} (l : Cover (terminal n) s113 xs) (r : Cover (terminal n) s68 ys) :
    Cover (terminal (n+1)) s166 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,4,3,5,6,5]) l r (by decide)

theorem r628 {n xs ys} (l : Cover (terminal n) s115 xs) (r : Cover (terminal n) s106 ys) :
    Cover (terminal (n+1)) s94 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2]) l r (by decide)

theorem r629 {n xs ys} (l : Cover (terminal n) s51 xs) (r : Cover (terminal n) s37 ys) :
    Cover (terminal (n+1)) s100 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2]) l r (by decide)

theorem r630 {n xs ys} (l : Cover (terminal n) s34 xs) (r : Cover (terminal n) s56 ys) :
    Cover (terminal (n+1)) s192 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,4,3,5,5]) l r (by decide)

theorem r631 {n xs ys} (l : Cover (terminal n) s212 xs) (r : Cover (terminal n) s193 ys) :
    Cover (terminal (n+1)) s192 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r632 {n xs ys} (l : Cover (terminal n) s86 xs) (r : Cover (terminal n) s64 ys) :
    Cover (terminal (n+1)) s192 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,4,3,5,5]) l r (by decide)

theorem r633 {n xs ys} (l : Cover (terminal n) s86 xs) (r : Cover (terminal n) s100 ys) :
    Cover (terminal (n+1)) s192 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,7,4,6,5,5]) l r (by decide)

theorem r634 {n xs ys} (l : Cover (terminal n) s34 xs) (r : Cover (terminal n) s89 ys) :
    Cover (terminal (n+1)) s192 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,7,4,3,6,5,5]) l r (by decide)

theorem r635 {n xs ys} (l : Cover (terminal n) s85 xs) (r : Cover (terminal n) s117 ys) :
    Cover (terminal (n+1)) s129 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r636 {n xs ys} (l : Cover (terminal n) s192 xs) (r : Cover (terminal n) s65 ys) :
    Cover (terminal (n+1)) s176 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,2]) l r (by decide)

theorem r637 {n xs ys} (l : Cover (terminal n) s175 xs) (r : Cover (terminal n) s65 ys) :
    Cover (terminal (n+1)) s144 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,2]) l r (by decide)

theorem r638 {n xs ys} (l : Cover (terminal n) s169 xs) (r : Cover (terminal n) s82 ys) :
    Cover (terminal (n+1)) s144 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,6,5]) l r (by decide)

theorem r639 {n xs ys} (l : Cover (terminal n) s167 xs) (r : Cover (terminal n) s54 ys) :
    Cover (terminal (n+1)) s155 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,2]) l r (by decide)

end QUniform.Tracks.Data
