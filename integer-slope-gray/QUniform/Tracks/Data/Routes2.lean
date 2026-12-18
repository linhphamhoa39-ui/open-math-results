import QUniform.Tracks.Data.Shapes

namespace QUniform.Tracks.Data

theorem r128 {n xs ys} (l : Cover (terminal n) s33 xs) (r : Cover (terminal n) s57 ys) :
    Cover (terminal (n+1)) s198 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,7,4,3,2,3,2,2]) l r (by decide)

theorem r129 {n xs ys} (l : Cover (terminal n) s96 xs) (r : Cover (terminal n) s106 ys) :
    Cover (terminal (n+1)) s56 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r130 {n xs ys} (l : Cover (terminal n) s95 xs) (r : Cover (terminal n) s72 ys) :
    Cover (terminal (n+1)) s56 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r131 {n xs ys} (l : Cover (terminal n) s50 xs) (r : Cover (terminal n) s106 ys) :
    Cover (terminal (n+1)) s148 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,3,2]) l r (by decide)

theorem r132 {n xs ys} (l : Cover (terminal n) s96 xs) (r : Cover (terminal n) s43 ys) :
    Cover (terminal (n+1)) s198 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,2,3,2]) l r (by decide)

theorem r133 {n xs ys} (l : Cover (terminal n) s155 xs) (r : Cover (terminal n) s148 ys) :
    Cover (terminal (n+1)) s198 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,2]) l r (by decide)

theorem r134 {n xs ys} (l : Cover (terminal n) s211 xs) (r : Cover (terminal n) s198 ys) :
    Cover (terminal (n+1)) s198 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,2]) l r (by decide)

theorem r135 {n xs ys} (l : Cover (terminal n) s212 xs) (r : Cover (terminal n) s201 ys) :
    Cover (terminal (n+1)) s198 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,2]) l r (by decide)

theorem r136 {n xs ys} (l : Cover (terminal n) s85 xs) (r : Cover (terminal n) s65 ys) :
    Cover (terminal (n+1)) s198 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,7,4,3,2,3,2,2]) l r (by decide)

theorem r137 {n xs ys} (l : Cover (terminal n) s56 xs) (r : Cover (terminal n) s148 ys) :
    Cover (terminal (n+1)) s43 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,5]) l r (by decide)

theorem r138 {n xs ys} (l : Cover (terminal n) s198 xs) (r : Cover (terminal n) s198 ys) :
    Cover (terminal (n+1)) s182 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,2]) l r (by decide)

theorem r139 {n xs ys} (l : Cover (terminal n) s159 xs) (r : Cover (terminal n) s148 ys) :
    Cover (terminal (n+1)) s189 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,2]) l r (by decide)

theorem r140 {n xs ys} (l : Cover (terminal n) s156 xs) (r : Cover (terminal n) s141 ys) :
    Cover (terminal (n+1)) s189 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,2]) l r (by decide)

theorem r141 {n xs ys} (l : Cover (terminal n) s104 xs) (r : Cover (terminal n) s72 ys) :
    Cover (terminal (n+1)) s189 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,2]) l r (by decide)

theorem r142 {n xs ys} (l : Cover (terminal n) s69 xs) (r : Cover (terminal n) s102 ys) :
    Cover (terminal (n+1)) s182 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,2,3,2]) l r (by decide)

theorem r143 {n xs ys} (l : Cover (terminal n) s191 xs) (r : Cover (terminal n) s206 ys) :
    Cover (terminal (n+1)) s174 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,2]) l r (by decide)

theorem r144 {n xs ys} (l : Cover (terminal n) s197 xs) (r : Cover (terminal n) s213 ys) :
    Cover (terminal (n+1)) s174 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,2]) l r (by decide)

theorem r145 {n xs ys} (l : Cover (terminal n) s150 xs) (r : Cover (terminal n) s155 ys) :
    Cover (terminal (n+1)) s174 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,2]) l r (by decide)

theorem r146 {n xs ys} (l : Cover (terminal n) s149 xs) (r : Cover (terminal n) s141 ys) :
    Cover (terminal (n+1)) s174 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,2]) l r (by decide)

theorem r147 {n xs ys} (l : Cover (terminal n) s92 xs) (r : Cover (terminal n) s148 ys) :
    Cover (terminal (n+1)) s65 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,5]) l r (by decide)

theorem r148 {n xs ys} (l : Cover (terminal n) s104 xs) (r : Cover (terminal n) s189 ys) :
    Cover (terminal (n+1)) s65 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,6,5]) l r (by decide)

theorem r149 {n xs ys} (l : Cover (terminal n) s104 xs) (r : Cover (terminal n) s72 ys) :
    Cover (terminal (n+1)) s64 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,6,5]) l r (by decide)

theorem r150 {n xs ys} (l : Cover (terminal n) s128 xs) (r : Cover (terminal n) s72 ys) :
    Cover (terminal (n+1)) s174 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,4,3,2,2]) l r (by decide)

theorem r151 {n xs ys} (l : Cover (terminal n) s66 xs) (r : Cover (terminal n) s72 ys) :
    Cover (terminal (n+1)) s174 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,2]) l r (by decide)

theorem r152 {n xs ys} (l : Cover (terminal n) s86 xs) (r : Cover (terminal n) s72 ys) :
    Cover (terminal (n+1)) s100 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2]) l r (by decide)

theorem r153 {n xs ys} (l : Cover (terminal n) s85 xs) (r : Cover (terminal n) s208 ys) :
    Cover (terminal (n+1)) s54 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,2]) l r (by decide)

theorem r154 {n xs ys} (l : Cover (terminal n) s202 xs) (r : Cover (terminal n) s128 ys) :
    Cover (terminal (n+1)) s193 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,0,7,4,3,2,2,3,2]) l r (by decide)

theorem r155 {n xs ys} (l : Cover (terminal n) s155 xs) (r : Cover (terminal n) s18 ys) :
    Cover (terminal (n+1)) s193 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,3,2]) l r (by decide)

theorem r156 {n xs ys} (l : Cover (terminal n) s152 xs) (r : Cover (terminal n) s73 ys) :
    Cover (terminal (n+1)) s211 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,3,2,2]) l r (by decide)

theorem r157 {n xs ys} (l : Cover (terminal n) s174 xs) (r : Cover (terminal n) s41 ys) :
    Cover (terminal (n+1)) s211 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,2,3,2]) l r (by decide)

theorem r158 {n xs ys} (l : Cover (terminal n) s182 xs) (r : Cover (terminal n) s43 ys) :
    Cover (terminal (n+1)) s211 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,2,3,2]) l r (by decide)

theorem r159 {n xs ys} (l : Cover (terminal n) s155 xs) (r : Cover (terminal n) s26 ys) :
    Cover (terminal (n+1)) s211 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,2,3,2]) l r (by decide)

theorem r160 {n xs ys} (l : Cover (terminal n) s178 xs) (r : Cover (terminal n) s42 ys) :
    Cover (terminal (n+1)) s211 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,2,3,2]) l r (by decide)

theorem r161 {n xs ys} (l : Cover (terminal n) s206 xs) (r : Cover (terminal n) s100 ys) :
    Cover (terminal (n+1)) s211 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,3,2,3,2]) l r (by decide)

theorem r162 {n xs ys} (l : Cover (terminal n) s162 xs) (r : Cover (terminal n) s27 ys) :
    Cover (terminal (n+1)) s211 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,2,3,2]) l r (by decide)

theorem r163 {n xs ys} (l : Cover (terminal n) s210 xs) (r : Cover (terminal n) s128 ys) :
    Cover (terminal (n+1)) s211 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,3,2,3,2]) l r (by decide)

theorem r164 {n xs ys} (l : Cover (terminal n) s208 xs) (r : Cover (terminal n) s81 ys) :
    Cover (terminal (n+1)) s211 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,2,3,2]) l r (by decide)

theorem r165 {n xs ys} (l : Cover (terminal n) s206 xs) (r : Cover (terminal n) s80 ys) :
    Cover (terminal (n+1)) s211 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,2,3,2]) l r (by decide)

theorem r166 {n xs ys} (l : Cover (terminal n) s176 xs) (r : Cover (terminal n) s114 ys) :
    Cover (terminal (n+1)) s163 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,3,2,6,5]) l r (by decide)

theorem r167 {n xs ys} (l : Cover (terminal n) s43 xs) (r : Cover (terminal n) s182 ys) :
    Cover (terminal (n+1)) s37 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,2]) l r (by decide)

theorem r168 {n xs ys} (l : Cover (terminal n) s27 xs) (r : Cover (terminal n) s162 ys) :
    Cover (terminal (n+1)) s37 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,2]) l r (by decide)

theorem r169 {n xs ys} (l : Cover (terminal n) s181 xs) (r : Cover (terminal n) s43 ys) :
    Cover (terminal (n+1)) s194 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,3,2,3,6,5]) l r (by decide)

theorem r170 {n xs ys} (l : Cover (terminal n) s207 xs) (r : Cover (terminal n) s83 ys) :
    Cover (terminal (n+1)) s194 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,3,2,6,5]) l r (by decide)

theorem r171 {n xs ys} (l : Cover (terminal n) s161 xs) (r : Cover (terminal n) s27 ys) :
    Cover (terminal (n+1)) s194 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,3,2,3,6,5]) l r (by decide)

theorem r172 {n xs ys} (l : Cover (terminal n) s100 xs) (r : Cover (terminal n) s206 ys) :
    Cover (terminal (n+1)) s37 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,3,2]) l r (by decide)

theorem r173 {n xs ys} (l : Cover (terminal n) s58 xs) (r : Cover (terminal n) s148 ys) :
    Cover (terminal (n+1)) s47 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,5]) l r (by decide)

theorem r174 {n xs ys} (l : Cover (terminal n) s212 xs) (r : Cover (terminal n) s54 ys) :
    Cover (terminal (n+1)) s190 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r175 {n xs ys} (l : Cover (terminal n) s42 xs) (r : Cover (terminal n) s178 ys) :
    Cover (terminal (n+1)) s37 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,2]) l r (by decide)

theorem r176 {n xs ys} (l : Cover (terminal n) s26 xs) (r : Cover (terminal n) s155 ys) :
    Cover (terminal (n+1)) s37 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,2]) l r (by decide)

theorem r177 {n xs ys} (l : Cover (terminal n) s66 xs) (r : Cover (terminal n) s72 ys) :
    Cover (terminal (n+1)) s46 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,6,5]) l r (by decide)

theorem r178 {n xs ys} (l : Cover (terminal n) s66 xs) (r : Cover (terminal n) s82 ys) :
    Cover (terminal (n+1)) s50 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,6,5]) l r (by decide)

theorem r179 {n xs ys} (l : Cover (terminal n) s128 xs) (r : Cover (terminal n) s66 ys) :
    Cover (terminal (n+1)) s50 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,3,2,3,2]) l r (by decide)

theorem r180 {n xs ys} (l : Cover (terminal n) s61 xs) (r : Cover (terminal n) s106 ys) :
    Cover (terminal (n+1)) s39 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r181 {n xs ys} (l : Cover (terminal n) s64 xs) (r : Cover (terminal n) s210 ys) :
    Cover (terminal (n+1)) s45 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,5]) l r (by decide)

theorem r182 {n xs ys} (l : Cover (terminal n) s206 xs) (r : Cover (terminal n) s86 ys) :
    Cover (terminal (n+1)) s213 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,2,2]) l r (by decide)

theorem r183 {n xs ys} (l : Cover (terminal n) s162 xs) (r : Cover (terminal n) s36 ys) :
    Cover (terminal (n+1)) s213 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,2,2]) l r (by decide)

theorem r184 {n xs ys} (l : Cover (terminal n) s189 xs) (r : Cover (terminal n) s82 ys) :
    Cover (terminal (n+1)) s213 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,3,2,2]) l r (by decide)

theorem r185 {n xs ys} (l : Cover (terminal n) s189 xs) (r : Cover (terminal n) s66 ys) :
    Cover (terminal (n+1)) s213 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,2,2]) l r (by decide)

theorem r186 {n xs ys} (l : Cover (terminal n) s174 xs) (r : Cover (terminal n) s48 ys) :
    Cover (terminal (n+1)) s213 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,2,2]) l r (by decide)

theorem r187 {n xs ys} (l : Cover (terminal n) s56 xs) (r : Cover (terminal n) s165 ys) :
    Cover (terminal (n+1)) s45 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,5]) l r (by decide)

theorem r188 {n xs ys} (l : Cover (terminal n) s155 xs) (r : Cover (terminal n) s34 ys) :
    Cover (terminal (n+1)) s213 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,2,2]) l r (by decide)

theorem r189 {n xs ys} (l : Cover (terminal n) s141 xs) (r : Cover (terminal n) s22 ys) :
    Cover (terminal (n+1)) s213 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,2,2]) l r (by decide)

theorem r190 {n xs ys} (l : Cover (terminal n) s61 xs) (r : Cover (terminal n) s211 ys) :
    Cover (terminal (n+1)) s40 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r191 {n xs ys} (l : Cover (terminal n) s178 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s155 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,2]) l r (by decide)

end QUniform.Tracks.Data
