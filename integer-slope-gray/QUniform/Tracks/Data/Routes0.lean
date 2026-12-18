import QUniform.Tracks.Data.Shapes

namespace QUniform.Tracks.Data

theorem r0 {n xs ys} (l : Cover (terminal n) s1 xs) (r : Cover (terminal n) s0 ys) :
    Cover (terminal (n+1)) s1 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r1 {n xs ys} (l : Cover (terminal n) s1 xs) (r : Cover (terminal n) s1 ys) :
    Cover (terminal (n+1)) s87 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[2]) l r (by decide)

theorem r2 {n xs ys} (l : Cover (terminal n) s15 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s54 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,2]) l r (by decide)

theorem r3 {n xs ys} (l : Cover (terminal n) s11 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s37 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,2]) l r (by decide)

theorem r4 {n xs ys} (l : Cover (terminal n) s13 xs) (r : Cover (terminal n) s54 ys) :
    Cover (terminal (n+1)) s72 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,2]) l r (by decide)

theorem r5 {n xs ys} (l : Cover (terminal n) s8 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s18 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,2]) l r (by decide)

theorem r6 {n xs ys} (l : Cover (terminal n) s43 xs) (r : Cover (terminal n) s106 ys) :
    Cover (terminal (n+1)) s141 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,3,2]) l r (by decide)

theorem r7 {n xs ys} (l : Cover (terminal n) s20 xs) (r : Cover (terminal n) s155 ys) :
    Cover (terminal (n+1)) s18 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,2]) l r (by decide)

theorem r8 {n xs ys} (l : Cover (terminal n) s42 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s141 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,3,2]) l r (by decide)

theorem r9 {n xs ys} (l : Cover (terminal n) s21 xs) (r : Cover (terminal n) s162 ys) :
    Cover (terminal (n+1)) s18 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,2]) l r (by decide)

theorem r10 {n xs ys} (l : Cover (terminal n) s61 xs) (r : Cover (terminal n) s198 ys) :
    Cover (terminal (n+1)) s18 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,2]) l r (by decide)

theorem r11 {n xs ys} (l : Cover (terminal n) s34 xs) (r : Cover (terminal n) s155 ys) :
    Cover (terminal (n+1)) s72 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,2]) l r (by decide)

theorem r12 {n xs ys} (l : Cover (terminal n) s22 xs) (r : Cover (terminal n) s141 ys) :
    Cover (terminal (n+1)) s72 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,2]) l r (by decide)

theorem r13 {n xs ys} (l : Cover (terminal n) s36 xs) (r : Cover (terminal n) s162 ys) :
    Cover (terminal (n+1)) s72 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,2]) l r (by decide)

theorem r14 {n xs ys} (l : Cover (terminal n) s28 xs) (r : Cover (terminal n) s148 ys) :
    Cover (terminal (n+1)) s72 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,2]) l r (by decide)

theorem r15 {n xs ys} (l : Cover (terminal n) s31 xs) (r : Cover (terminal n) s152 ys) :
    Cover (terminal (n+1)) s72 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,2]) l r (by decide)

theorem r16 {n xs ys} (l : Cover (terminal n) s77 xs) (r : Cover (terminal n) s208 ys) :
    Cover (terminal (n+1)) s18 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,2]) l r (by decide)

theorem r17 {n xs ys} (l : Cover (terminal n) s76 xs) (r : Cover (terminal n) s206 ys) :
    Cover (terminal (n+1)) s18 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,2]) l r (by decide)

theorem r18 {n xs ys} (l : Cover (terminal n) s175 xs) (r : Cover (terminal n) s208 ys) :
    Cover (terminal (n+1)) s141 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,2]) l r (by decide)

theorem r19 {n xs ys} (l : Cover (terminal n) s9 xs) (r : Cover (terminal n) s106 ys) :
    Cover (terminal (n+1)) s18 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,2]) l r (by decide)

theorem r20 {n xs ys} (l : Cover (terminal n) s22 xs) (r : Cover (terminal n) s165 ys) :
    Cover (terminal (n+1)) s18 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,2]) l r (by decide)

theorem r21 {n xs ys} (l : Cover (terminal n) s1 xs) (r : Cover (terminal n) s1 ys) :
    Cover (terminal (n+1)) s15 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r22 {n xs ys} (l : Cover (terminal n) s15 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s11 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r23 {n xs ys} (l : Cover (terminal n) s87 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s87 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,2]) l r (by decide)

theorem r24 {n xs ys} (l : Cover (terminal n) s11 xs) (r : Cover (terminal n) s193 ys) :
    Cover (terminal (n+1)) s13 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,5]) l r (by decide)

theorem r25 {n xs ys} (l : Cover (terminal n) s11 xs) (r : Cover (terminal n) s54 ys) :
    Cover (terminal (n+1)) s54 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,2]) l r (by decide)

theorem r26 {n xs ys} (l : Cover (terminal n) s11 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s8 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r27 {n xs ys} (l : Cover (terminal n) s54 xs) (r : Cover (terminal n) s54 ys) :
    Cover (terminal (n+1)) s87 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,2]) l r (by decide)

theorem r28 {n xs ys} (l : Cover (terminal n) s37 xs) (r : Cover (terminal n) s37 ys) :
    Cover (terminal (n+1)) s87 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,2]) l r (by decide)

theorem r29 {n xs ys} (l : Cover (terminal n) s18 xs) (r : Cover (terminal n) s18 ys) :
    Cover (terminal (n+1)) s87 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,2]) l r (by decide)

theorem r30 {n xs ys} (l : Cover (terminal n) s69 xs) (r : Cover (terminal n) s201 ys) :
    Cover (terminal (n+1)) s43 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r31 {n xs ys} (l : Cover (terminal n) s87 xs) (r : Cover (terminal n) s193 ys) :
    Cover (terminal (n+1)) s106 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,2]) l r (by decide)

theorem r32 {n xs ys} (l : Cover (terminal n) s64 xs) (r : Cover (terminal n) s189 ys) :
    Cover (terminal (n+1)) s43 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,6,5]) l r (by decide)

theorem r33 {n xs ys} (l : Cover (terminal n) s72 xs) (r : Cover (terminal n) s189 ys) :
    Cover (terminal (n+1)) s106 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,2]) l r (by decide)

theorem r34 {n xs ys} (l : Cover (terminal n) s18 xs) (r : Cover (terminal n) s148 ys) :
    Cover (terminal (n+1)) s106 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[2]) l r (by decide)

theorem r35 {n xs ys} (l : Cover (terminal n) s43 xs) (r : Cover (terminal n) s106 ys) :
    Cover (terminal (n+1)) s20 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r36 {n xs ys} (l : Cover (terminal n) s182 xs) (r : Cover (terminal n) s106 ys) :
    Cover (terminal (n+1)) s155 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,2]) l r (by decide)

theorem r37 {n xs ys} (l : Cover (terminal n) s174 xs) (r : Cover (terminal n) s72 ys) :
    Cover (terminal (n+1)) s155 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,2]) l r (by decide)

theorem r38 {n xs ys} (l : Cover (terminal n) s64 xs) (r : Cover (terminal n) s72 ys) :
    Cover (terminal (n+1)) s42 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,6,5]) l r (by decide)

theorem r39 {n xs ys} (l : Cover (terminal n) s68 xs) (r : Cover (terminal n) s106 ys) :
    Cover (terminal (n+1)) s42 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r40 {n xs ys} (l : Cover (terminal n) s42 xs) (r : Cover (terminal n) s193 ys) :
    Cover (terminal (n+1)) s21 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r41 {n xs ys} (l : Cover (terminal n) s178 xs) (r : Cover (terminal n) s193 ys) :
    Cover (terminal (n+1)) s162 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,2]) l r (by decide)

theorem r42 {n xs ys} (l : Cover (terminal n) s141 xs) (r : Cover (terminal n) s148 ys) :
    Cover (terminal (n+1)) s162 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,2]) l r (by decide)

theorem r43 {n xs ys} (l : Cover (terminal n) s21 xs) (r : Cover (terminal n) s57 ys) :
    Cover (terminal (n+1)) s162 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,7,4,3,2,3,2,2]) l r (by decide)

theorem r44 {n xs ys} (l : Cover (terminal n) s43 xs) (r : Cover (terminal n) s198 ys) :
    Cover (terminal (n+1)) s21 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r45 {n xs ys} (l : Cover (terminal n) s182 xs) (r : Cover (terminal n) s198 ys) :
    Cover (terminal (n+1)) s162 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,2]) l r (by decide)

theorem r46 {n xs ys} (l : Cover (terminal n) s20 xs) (r : Cover (terminal n) s56 ys) :
    Cover (terminal (n+1)) s162 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,7,4,3,2,3,2,2]) l r (by decide)

theorem r47 {n xs ys} (l : Cover (terminal n) s174 xs) (r : Cover (terminal n) s189 ys) :
    Cover (terminal (n+1)) s162 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,2]) l r (by decide)

theorem r48 {n xs ys} (l : Cover (terminal n) s77 xs) (r : Cover (terminal n) s65 ys) :
    Cover (terminal (n+1)) s162 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,7,4,3,2,3,2,2]) l r (by decide)

theorem r49 {n xs ys} (l : Cover (terminal n) s76 xs) (r : Cover (terminal n) s64 ys) :
    Cover (terminal (n+1)) s162 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,7,4,3,2,3,2,2]) l r (by decide)

theorem r50 {n xs ys} (l : Cover (terminal n) s100 xs) (r : Cover (terminal n) s189 ys) :
    Cover (terminal (n+1)) s61 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r51 {n xs ys} (l : Cover (terminal n) s87 xs) (r : Cover (terminal n) s54 ys) :
    Cover (terminal (n+1)) s198 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,2]) l r (by decide)

theorem r52 {n xs ys} (l : Cover (terminal n) s206 xs) (r : Cover (terminal n) s189 ys) :
    Cover (terminal (n+1)) s198 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,3,2]) l r (by decide)

theorem r53 {n xs ys} (l : Cover (terminal n) s43 xs) (r : Cover (terminal n) s68 ys) :
    Cover (terminal (n+1)) s34 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,6,5]) l r (by decide)

theorem r54 {n xs ys} (l : Cover (terminal n) s43 xs) (r : Cover (terminal n) s211 ys) :
    Cover (terminal (n+1)) s22 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r55 {n xs ys} (l : Cover (terminal n) s21 xs) (r : Cover (terminal n) s163 ys) :
    Cover (terminal (n+1)) s36 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,2]) l r (by decide)

theorem r56 {n xs ys} (l : Cover (terminal n) s37 xs) (r : Cover (terminal n) s193 ys) :
    Cover (terminal (n+1)) s36 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r57 {n xs ys} (l : Cover (terminal n) s77 xs) (r : Cover (terminal n) s194 ys) :
    Cover (terminal (n+1)) s36 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,2]) l r (by decide)

theorem r58 {n xs ys} (l : Cover (terminal n) s47 xs) (r : Cover (terminal n) s190 ys) :
    Cover (terminal (n+1)) s36 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,6,5]) l r (by decide)

theorem r59 {n xs ys} (l : Cover (terminal n) s46 xs) (r : Cover (terminal n) s206 ys) :
    Cover (terminal (n+1)) s28 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,5]) l r (by decide)

theorem r60 {n xs ys} (l : Cover (terminal n) s50 xs) (r : Cover (terminal n) s211 ys) :
    Cover (terminal (n+1)) s28 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r61 {n xs ys} (l : Cover (terminal n) s46 xs) (r : Cover (terminal n) s72 ys) :
    Cover (terminal (n+1)) s148 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,2]) l r (by decide)

theorem r62 {n xs ys} (l : Cover (terminal n) s39 xs) (r : Cover (terminal n) s18 ys) :
    Cover (terminal (n+1)) s148 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,2]) l r (by decide)

theorem r63 {n xs ys} (l : Cover (terminal n) s45 xs) (r : Cover (terminal n) s213 ys) :
    Cover (terminal (n+1)) s22 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

end QUniform.Tracks.Data
