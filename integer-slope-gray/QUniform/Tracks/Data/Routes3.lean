import QUniform.Tracks.Data.Shapes

namespace QUniform.Tracks.Data

theorem r192 {n xs ys} (l : Cover (terminal n) s43 xs) (r : Cover (terminal n) s118 ys) :
    Cover (terminal (n+1)) s147 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,3,2]) l r (by decide)

theorem r193 {n xs ys} (l : Cover (terminal n) s54 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s51 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r194 {n xs ys} (l : Cover (terminal n) s76 xs) (r : Cover (terminal n) s206 ys) :
    Cover (terminal (n+1)) s123 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2]) l r (by decide)

theorem r195 {n xs ys} (l : Cover (terminal n) s96 xs) (r : Cover (terminal n) s106 ys) :
    Cover (terminal (n+1)) s148 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,4,3,2,2]) l r (by decide)

theorem r196 {n xs ys} (l : Cover (terminal n) s30 xs) (r : Cover (terminal n) s74 ys) :
    Cover (terminal (n+1)) s129 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,6,5]) l r (by decide)

theorem r197 {n xs ys} (l : Cover (terminal n) s64 xs) (r : Cover (terminal n) s80 ys) :
    Cover (terminal (n+1)) s129 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,6,5]) l r (by decide)

theorem r198 {n xs ys} (l : Cover (terminal n) s69 xs) (r : Cover (terminal n) s129 ys) :
    Cover (terminal (n+1)) s129 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r199 {n xs ys} (l : Cover (terminal n) s68 xs) (r : Cover (terminal n) s115 ys) :
    Cover (terminal (n+1)) s129 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r200 {n xs ys} (l : Cover (terminal n) s34 xs) (r : Cover (terminal n) s155 ys) :
    Cover (terminal (n+1)) s128 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2]) l r (by decide)

theorem r201 {n xs ys} (l : Cover (terminal n) s69 xs) (r : Cover (terminal n) s193 ys) :
    Cover (terminal (n+1)) s128 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2]) l r (by decide)

theorem r202 {n xs ys} (l : Cover (terminal n) s86 xs) (r : Cover (terminal n) s206 ys) :
    Cover (terminal (n+1)) s128 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2]) l r (by decide)

theorem r203 {n xs ys} (l : Cover (terminal n) s51 xs) (r : Cover (terminal n) s178 ys) :
    Cover (terminal (n+1)) s128 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2]) l r (by decide)

theorem r204 {n xs ys} (l : Cover (terminal n) s26 xs) (r : Cover (terminal n) s56 ys) :
    Cover (terminal (n+1)) s129 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,6,5]) l r (by decide)

theorem r205 {n xs ys} (l : Cover (terminal n) s56 xs) (r : Cover (terminal n) s26 ys) :
    Cover (terminal (n+1)) s129 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,6,5]) l r (by decide)

theorem r206 {n xs ys} (l : Cover (terminal n) s161 xs) (r : Cover (terminal n) s162 ys) :
    Cover (terminal (n+1)) s189 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,2]) l r (by decide)

theorem r207 {n xs ys} (l : Cover (terminal n) s152 xs) (r : Cover (terminal n) s74 ys) :
    Cover (terminal (n+1)) s212 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,3,2,2]) l r (by decide)

theorem r208 {n xs ys} (l : Cover (terminal n) s189 xs) (r : Cover (terminal n) s80 ys) :
    Cover (terminal (n+1)) s212 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,3,2,2]) l r (by decide)

theorem r209 {n xs ys} (l : Cover (terminal n) s182 xs) (r : Cover (terminal n) s50 ys) :
    Cover (terminal (n+1)) s212 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,2,3,2]) l r (by decide)

theorem r210 {n xs ys} (l : Cover (terminal n) s189 xs) (r : Cover (terminal n) s64 ys) :
    Cover (terminal (n+1)) s212 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,2,2]) l r (by decide)

theorem r211 {n xs ys} (l : Cover (terminal n) s174 xs) (r : Cover (terminal n) s46 ys) :
    Cover (terminal (n+1)) s212 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,2,2]) l r (by decide)

theorem r212 {n xs ys} (l : Cover (terminal n) s162 xs) (r : Cover (terminal n) s33 ys) :
    Cover (terminal (n+1)) s212 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,2,3,2]) l r (by decide)

theorem r213 {n xs ys} (l : Cover (terminal n) s123 xs) (r : Cover (terminal n) s26 ys) :
    Cover (terminal (n+1)) s210 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,2,2]) l r (by decide)

theorem r214 {n xs ys} (l : Cover (terminal n) s184 xs) (r : Cover (terminal n) s178 ys) :
    Cover (terminal (n+1)) s210 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,2]) l r (by decide)

theorem r215 {n xs ys} (l : Cover (terminal n) s201 xs) (r : Cover (terminal n) s193 ys) :
    Cover (terminal (n+1)) s210 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,2]) l r (by decide)

theorem r216 {n xs ys} (l : Cover (terminal n) s210 xs) (r : Cover (terminal n) s206 ys) :
    Cover (terminal (n+1)) s210 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,2]) l r (by decide)

theorem r217 {n xs ys} (l : Cover (terminal n) s28 xs) (r : Cover (terminal n) s56 ys) :
    Cover (terminal (n+1)) s210 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,0,4,3,2,2,2]) l r (by decide)

theorem r218 {n xs ys} (l : Cover (terminal n) s165 xs) (r : Cover (terminal n) s155 ys) :
    Cover (terminal (n+1)) s210 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,2]) l r (by decide)

theorem r219 {n xs ys} (l : Cover (terminal n) s37 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s165 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,2]) l r (by decide)

theorem r220 {n xs ys} (l : Cover (terminal n) s148 xs) (r : Cover (terminal n) s56 ys) :
    Cover (terminal (n+1)) s212 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,3,2,2]) l r (by decide)

theorem r221 {n xs ys} (l : Cover (terminal n) s148 xs) (r : Cover (terminal n) s26 ys) :
    Cover (terminal (n+1)) s212 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,2,2]) l r (by decide)

theorem r222 {n xs ys} (l : Cover (terminal n) s208 xs) (r : Cover (terminal n) s85 ys) :
    Cover (terminal (n+1)) s212 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,2,3,2]) l r (by decide)

theorem r223 {n xs ys} (l : Cover (terminal n) s119 xs) (r : Cover (terminal n) s211 ys) :
    Cover (terminal (n+1)) s128 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2]) l r (by decide)

theorem r224 {n xs ys} (l : Cover (terminal n) s103 xs) (r : Cover (terminal n) s85 ys) :
    Cover (terminal (n+1)) s201 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,2,3,2]) l r (by decide)

theorem r225 {n xs ys} (l : Cover (terminal n) s206 xs) (r : Cover (terminal n) s64 ys) :
    Cover (terminal (n+1)) s203 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2]) l r (by decide)

theorem r226 {n xs ys} (l : Cover (terminal n) s160 xs) (r : Cover (terminal n) s74 ys) :
    Cover (terminal (n+1)) s202 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,7,4,2,3,6,5]) l r (by decide)

theorem r227 {n xs ys} (l : Cover (terminal n) s195 xs) (r : Cover (terminal n) s80 ys) :
    Cover (terminal (n+1)) s202 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,7,4,2,3,6,5]) l r (by decide)

theorem r228 {n xs ys} (l : Cover (terminal n) s211 xs) (r : Cover (terminal n) s68 ys) :
    Cover (terminal (n+1)) s203 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2]) l r (by decide)

theorem r229 {n xs ys} (l : Cover (terminal n) s181 xs) (r : Cover (terminal n) s111 ys) :
    Cover (terminal (n+1)) s202 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,7,4,2,3,6,5]) l r (by decide)

theorem r230 {n xs ys} (l : Cover (terminal n) s202 xs) (r : Cover (terminal n) s64 ys) :
    Cover (terminal (n+1)) s202 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,0,7,4,2,3,6,5]) l r (by decide)

theorem r231 {n xs ys} (l : Cover (terminal n) s161 xs) (r : Cover (terminal n) s109 ys) :
    Cover (terminal (n+1)) s202 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,7,4,2,3,6,5]) l r (by decide)

theorem r232 {n xs ys} (l : Cover (terminal n) s212 xs) (r : Cover (terminal n) s69 ys) :
    Cover (terminal (n+1)) s203 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2]) l r (by decide)

theorem r233 {n xs ys} (l : Cover (terminal n) s180 xs) (r : Cover (terminal n) s76 ys) :
    Cover (terminal (n+1)) s202 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,7,4,2,3,6,5]) l r (by decide)

theorem r234 {n xs ys} (l : Cover (terminal n) s207 xs) (r : Cover (terminal n) s140 ys) :
    Cover (terminal (n+1)) s202 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,7,4,2,6,5]) l r (by decide)

theorem r235 {n xs ys} (l : Cover (terminal n) s159 xs) (r : Cover (terminal n) s56 ys) :
    Cover (terminal (n+1)) s202 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,7,4,2,3,6,5]) l r (by decide)

theorem r236 {n xs ys} (l : Cover (terminal n) s87 xs) (r : Cover (terminal n) s11 ys) :
    Cover (terminal (n+1)) s211 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,2,3,2]) l r (by decide)

theorem r237 {n xs ys} (l : Cover (terminal n) s58 xs) (r : Cover (terminal n) s18 ys) :
    Cover (terminal (n+1)) s46 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,6,5]) l r (by decide)

theorem r238 {n xs ys} (l : Cover (terminal n) s3 xs) (r : Cover (terminal n) s148 ys) :
    Cover (terminal (n+1)) s12 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,5]) l r (by decide)

theorem r239 {n xs ys} (l : Cover (terminal n) s8 xs) (r : Cover (terminal n) s167 ys) :
    Cover (terminal (n+1)) s12 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,5]) l r (by decide)

theorem r240 {n xs ys} (l : Cover (terminal n) s16 xs) (r : Cover (terminal n) s106 ys) :
    Cover (terminal (n+1)) s11 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r241 {n xs ys} (l : Cover (terminal n) s26 xs) (r : Cover (terminal n) s148 ys) :
    Cover (terminal (n+1)) s54 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,2]) l r (by decide)

theorem r242 {n xs ys} (l : Cover (terminal n) s3 xs) (r : Cover (terminal n) s18 ys) :
    Cover (terminal (n+1)) s54 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,2]) l r (by decide)

theorem r243 {n xs ys} (l : Cover (terminal n) s210 xs) (r : Cover (terminal n) s82 ys) :
    Cover (terminal (n+1)) s211 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,2,3,2]) l r (by decide)

theorem r244 {n xs ys} (l : Cover (terminal n) s106 xs) (r : Cover (terminal n) s12 ys) :
    Cover (terminal (n+1)) s211 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,2,3,2]) l r (by decide)

theorem r245 {n xs ys} (l : Cover (terminal n) s154 xs) (r : Cover (terminal n) s30 ys) :
    Cover (terminal (n+1)) s193 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,7,4,3,2,3,2,3,2]) l r (by decide)

theorem r246 {n xs ys} (l : Cover (terminal n) s32 xs) (r : Cover (terminal n) s18 ys) :
    Cover (terminal (n+1)) s99 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2]) l r (by decide)

theorem r247 {n xs ys} (l : Cover (terminal n) s39 xs) (r : Cover (terminal n) s20 ys) :
    Cover (terminal (n+1)) s129 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,6,5]) l r (by decide)

theorem r248 {n xs ys} (l : Cover (terminal n) s20 xs) (r : Cover (terminal n) s39 ys) :
    Cover (terminal (n+1)) s129 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,6,5]) l r (by decide)

theorem r249 {n xs ys} (l : Cover (terminal n) s42 xs) (r : Cover (terminal n) s60 ys) :
    Cover (terminal (n+1)) s129 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,6,5]) l r (by decide)

theorem r250 {n xs ys} (l : Cover (terminal n) s43 xs) (r : Cover (terminal n) s50 ys) :
    Cover (terminal (n+1)) s97 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r251 {n xs ys} (l : Cover (terminal n) s211 xs) (r : Cover (terminal n) s118 ys) :
    Cover (terminal (n+1)) s212 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,3,2,2]) l r (by decide)

theorem r252 {n xs ys} (l : Cover (terminal n) s129 xs) (r : Cover (terminal n) s188 ys) :
    Cover (terminal (n+1)) s130 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,3,2,3,5]) l r (by decide)

theorem r253 {n xs ys} (l : Cover (terminal n) s92 xs) (r : Cover (terminal n) s155 ys) :
    Cover (terminal (n+1)) s72 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,2]) l r (by decide)

theorem r254 {n xs ys} (l : Cover (terminal n) s32 xs) (r : Cover (terminal n) s56 ys) :
    Cover (terminal (n+1)) s68 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,2]) l r (by decide)

theorem r255 {n xs ys} (l : Cover (terminal n) s68 xs) (r : Cover (terminal n) s12 ys) :
    Cover (terminal (n+1)) s67 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,2]) l r (by decide)

end QUniform.Tracks.Data
