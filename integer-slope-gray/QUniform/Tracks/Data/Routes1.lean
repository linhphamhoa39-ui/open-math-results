import QUniform.Tracks.Data.Shapes

namespace QUniform.Tracks.Data

theorem r64 {n xs ys} (l : Cover (terminal n) s40 xs) (r : Cover (terminal n) s155 ys) :
    Cover (terminal (n+1)) s31 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,5]) l r (by decide)

theorem r65 {n xs ys} (l : Cover (terminal n) s147 xs) (r : Cover (terminal n) s165 ys) :
    Cover (terminal (n+1)) s152 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,2]) l r (by decide)

theorem r66 {n xs ys} (l : Cover (terminal n) s51 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s152 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,2]) l r (by decide)

theorem r67 {n xs ys} (l : Cover (terminal n) s40 xs) (r : Cover (terminal n) s18 ys) :
    Cover (terminal (n+1)) s152 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,2]) l r (by decide)

theorem r68 {n xs ys} (l : Cover (terminal n) s123 xs) (r : Cover (terminal n) s148 ys) :
    Cover (terminal (n+1)) s77 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,5]) l r (by decide)

theorem r69 {n xs ys} (l : Cover (terminal n) s129 xs) (r : Cover (terminal n) s193 ys) :
    Cover (terminal (n+1)) s77 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r70 {n xs ys} (l : Cover (terminal n) s128 xs) (r : Cover (terminal n) s189 ys) :
    Cover (terminal (n+1)) s77 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r71 {n xs ys} (l : Cover (terminal n) s34 xs) (r : Cover (terminal n) s56 ys) :
    Cover (terminal (n+1)) s208 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,0,7,4,3,2,3,2,2]) l r (by decide)

theorem r72 {n xs ys} (l : Cover (terminal n) s212 xs) (r : Cover (terminal n) s193 ys) :
    Cover (terminal (n+1)) s208 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,3,2]) l r (by decide)

theorem r73 {n xs ys} (l : Cover (terminal n) s210 xs) (r : Cover (terminal n) s189 ys) :
    Cover (terminal (n+1)) s208 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,3,2]) l r (by decide)

theorem r74 {n xs ys} (l : Cover (terminal n) s165 xs) (r : Cover (terminal n) s148 ys) :
    Cover (terminal (n+1)) s208 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,2]) l r (by decide)

theorem r75 {n xs ys} (l : Cover (terminal n) s128 xs) (r : Cover (terminal n) s72 ys) :
    Cover (terminal (n+1)) s76 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r76 {n xs ys} (l : Cover (terminal n) s210 xs) (r : Cover (terminal n) s72 ys) :
    Cover (terminal (n+1)) s206 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,3,2]) l r (by decide)

theorem r77 {n xs ys} (l : Cover (terminal n) s201 xs) (r : Cover (terminal n) s54 ys) :
    Cover (terminal (n+1)) s206 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,3,2]) l r (by decide)

theorem r78 {n xs ys} (l : Cover (terminal n) s203 xs) (r : Cover (terminal n) s198 ys) :
    Cover (terminal (n+1)) s175 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r79 {n xs ys} (l : Cover (terminal n) s202 xs) (r : Cover (terminal n) s189 ys) :
    Cover (terminal (n+1)) s175 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,6,5]) l r (by decide)

theorem r80 {n xs ys} (l : Cover (terminal n) s11 xs) (r : Cover (terminal n) s193 ys) :
    Cover (terminal (n+1)) s9 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r81 {n xs ys} (l : Cover (terminal n) s12 xs) (r : Cover (terminal n) s106 ys) :
    Cover (terminal (n+1)) s8 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r82 {n xs ys} (l : Cover (terminal n) s106 xs) (r : Cover (terminal n) s106 ys) :
    Cover (terminal (n+1)) s87 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,2]) l r (by decide)

theorem r83 {n xs ys} (l : Cover (terminal n) s72 xs) (r : Cover (terminal n) s72 ys) :
    Cover (terminal (n+1)) s87 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,2]) l r (by decide)

theorem r84 {n xs ys} (l : Cover (terminal n) s11 xs) (r : Cover (terminal n) s99 ys) :
    Cover (terminal (n+1)) s106 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,2,2]) l r (by decide)

theorem r85 {n xs ys} (l : Cover (terminal n) s8 xs) (r : Cover (terminal n) s42 ys) :
    Cover (terminal (n+1)) s106 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,2,3,2]) l r (by decide)

theorem r86 {n xs ys} (l : Cover (terminal n) s69 xs) (r : Cover (terminal n) s99 ys) :
    Cover (terminal (n+1)) s208 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,0,4,3,2,2,2]) l r (by decide)

theorem r87 {n xs ys} (l : Cover (terminal n) s97 xs) (r : Cover (terminal n) s42 ys) :
    Cover (terminal (n+1)) s208 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,0,4,3,2,2,3,2]) l r (by decide)

theorem r88 {n xs ys} (l : Cover (terminal n) s130 xs) (r : Cover (terminal n) s106 ys) :
    Cover (terminal (n+1)) s76 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r89 {n xs ys} (l : Cover (terminal n) s42 xs) (r : Cover (terminal n) s67 ys) :
    Cover (terminal (n+1)) s165 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,2,2]) l r (by decide)

theorem r90 {n xs ys} (l : Cover (terminal n) s42 xs) (r : Cover (terminal n) s60 ys) :
    Cover (terminal (n+1)) s87 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,2,3,2]) l r (by decide)

theorem r91 {n xs ys} (l : Cover (terminal n) s22 xs) (r : Cover (terminal n) s58 ys) :
    Cover (terminal (n+1)) s162 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,7,4,3,2,3,2,2]) l r (by decide)

theorem r92 {n xs ys} (l : Cover (terminal n) s51 xs) (r : Cover (terminal n) s102 ys) :
    Cover (terminal (n+1)) s162 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,2,3,2]) l r (by decide)

theorem r93 {n xs ys} (l : Cover (terminal n) s97 xs) (r : Cover (terminal n) s129 ys) :
    Cover (terminal (n+1)) s162 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,4,3,2,2,3,2]) l r (by decide)

theorem r94 {n xs ys} (l : Cover (terminal n) s87 xs) (r : Cover (terminal n) s1 ys) :
    Cover (terminal (n+1)) s193 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,2]) l r (by decide)

theorem r95 {n xs ys} (l : Cover (terminal n) s11 xs) (r : Cover (terminal n) s54 ys) :
    Cover (terminal (n+1)) s11 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,6,5]) l r (by decide)

theorem r96 {n xs ys} (l : Cover (terminal n) s8 xs) (r : Cover (terminal n) s37 ys) :
    Cover (terminal (n+1)) s11 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,6,5]) l r (by decide)

theorem r97 {n xs ys} (l : Cover (terminal n) s3 xs) (r : Cover (terminal n) s18 ys) :
    Cover (terminal (n+1)) s11 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,6,5]) l r (by decide)

theorem r98 {n xs ys} (l : Cover (terminal n) s87 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s69 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r99 {n xs ys} (l : Cover (terminal n) s87 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s201 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,2]) l r (by decide)

theorem r100 {n xs ys} (l : Cover (terminal n) s102 xs) (r : Cover (terminal n) s54 ys) :
    Cover (terminal (n+1)) s64 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,6,5]) l r (by decide)

theorem r101 {n xs ys} (l : Cover (terminal n) s102 xs) (r : Cover (terminal n) s54 ys) :
    Cover (terminal (n+1)) s189 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,2]) l r (by decide)

theorem r102 {n xs ys} (l : Cover (terminal n) s69 xs) (r : Cover (terminal n) s193 ys) :
    Cover (terminal (n+1)) s72 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,2]) l r (by decide)

theorem r103 {n xs ys} (l : Cover (terminal n) s97 xs) (r : Cover (terminal n) s37 ys) :
    Cover (terminal (n+1)) s64 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,6,5]) l r (by decide)

theorem r104 {n xs ys} (l : Cover (terminal n) s92 xs) (r : Cover (terminal n) s18 ys) :
    Cover (terminal (n+1)) s64 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,6,5]) l r (by decide)

theorem r105 {n xs ys} (l : Cover (terminal n) s97 xs) (r : Cover (terminal n) s37 ys) :
    Cover (terminal (n+1)) s189 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,2]) l r (by decide)

theorem r106 {n xs ys} (l : Cover (terminal n) s92 xs) (r : Cover (terminal n) s18 ys) :
    Cover (terminal (n+1)) s189 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,2]) l r (by decide)

theorem r107 {n xs ys} (l : Cover (terminal n) s42 xs) (r : Cover (terminal n) s54 ys) :
    Cover (terminal (n+1)) s148 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,2]) l r (by decide)

theorem r108 {n xs ys} (l : Cover (terminal n) s46 xs) (r : Cover (terminal n) s7 ys) :
    Cover (terminal (n+1)) s193 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,0,7,4,3,2,3,2,2]) l r (by decide)

theorem r109 {n xs ys} (l : Cover (terminal n) s54 xs) (r : Cover (terminal n) s54 ys) :
    Cover (terminal (n+1)) s182 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,2]) l r (by decide)

theorem r110 {n xs ys} (l : Cover (terminal n) s189 xs) (r : Cover (terminal n) s189 ys) :
    Cover (terminal (n+1)) s182 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,2]) l r (by decide)

theorem r111 {n xs ys} (l : Cover (terminal n) s69 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s174 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,2]) l r (by decide)

theorem r112 {n xs ys} (l : Cover (terminal n) s87 xs) (r : Cover (terminal n) s54 ys) :
    Cover (terminal (n+1)) s68 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r113 {n xs ys} (l : Cover (terminal n) s206 xs) (r : Cover (terminal n) s72 ys) :
    Cover (terminal (n+1)) s193 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,3,2]) l r (by decide)

theorem r114 {n xs ys} (l : Cover (terminal n) s189 xs) (r : Cover (terminal n) s72 ys) :
    Cover (terminal (n+1)) s178 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,2]) l r (by decide)

theorem r115 {n xs ys} (l : Cover (terminal n) s211 xs) (r : Cover (terminal n) s106 ys) :
    Cover (terminal (n+1)) s193 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,2]) l r (by decide)

theorem r116 {n xs ys} (l : Cover (terminal n) s56 xs) (r : Cover (terminal n) s18 ys) :
    Cover (terminal (n+1)) s42 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,6,5]) l r (by decide)

theorem r117 {n xs ys} (l : Cover (terminal n) s193 xs) (r : Cover (terminal n) s54 ys) :
    Cover (terminal (n+1)) s193 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,3,2]) l r (by decide)

theorem r118 {n xs ys} (l : Cover (terminal n) s88 xs) (r : Cover (terminal n) s148 ys) :
    Cover (terminal (n+1)) s57 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,5]) l r (by decide)

theorem r119 {n xs ys} (l : Cover (terminal n) s68 xs) (r : Cover (terminal n) s198 ys) :
    Cover (terminal (n+1)) s43 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r120 {n xs ys} (l : Cover (terminal n) s148 xs) (r : Cover (terminal n) s148 ys) :
    Cover (terminal (n+1)) s182 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,2]) l r (by decide)

theorem r121 {n xs ys} (l : Cover (terminal n) s123 xs) (r : Cover (terminal n) s18 ys) :
    Cover (terminal (n+1)) s174 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,0,4,3,2,2]) l r (by decide)

theorem r122 {n xs ys} (l : Cover (terminal n) s58 xs) (r : Cover (terminal n) s18 ys) :
    Cover (terminal (n+1)) s174 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,2]) l r (by decide)

theorem r123 {n xs ys} (l : Cover (terminal n) s129 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s174 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,4,3,2,2]) l r (by decide)

theorem r124 {n xs ys} (l : Cover (terminal n) s58 xs) (r : Cover (terminal n) s148 ys) :
    Cover (terminal (n+1)) s72 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,2]) l r (by decide)

theorem r125 {n xs ys} (l : Cover (terminal n) s66 xs) (r : Cover (terminal n) s189 ys) :
    Cover (terminal (n+1)) s72 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,2]) l r (by decide)

theorem r126 {n xs ys} (l : Cover (terminal n) s33 xs) (r : Cover (terminal n) s57 ys) :
    Cover (terminal (n+1)) s68 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,2]) l r (by decide)

theorem r127 {n xs ys} (l : Cover (terminal n) s60 xs) (r : Cover (terminal n) s193 ys) :
    Cover (terminal (n+1)) s18 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,2]) l r (by decide)

end QUniform.Tracks.Data
