import QUniform.Tracks.Data.Shapes

namespace QUniform.Tracks.Data

theorem r256 {n xs ys} (l : Cover (terminal n) s50 xs) (r : Cover (terminal n) s9 ys) :
    Cover (terminal (n+1)) s67 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,2]) l r (by decide)

theorem r257 {n xs ys} (l : Cover (terminal n) s102 xs) (r : Cover (terminal n) s121 ys) :
    Cover (terminal (n+1)) s60 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r258 {n xs ys} (l : Cover (terminal n) s88 xs) (r : Cover (terminal n) s155 ys) :
    Cover (terminal (n+1)) s58 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,5]) l r (by decide)

theorem r259 {n xs ys} (l : Cover (terminal n) s46 xs) (r : Cover (terminal n) s46 ys) :
    Cover (terminal (n+1)) s102 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,3,5]) l r (by decide)

theorem r260 {n xs ys} (l : Cover (terminal n) s95 xs) (r : Cover (terminal n) s206 ys) :
    Cover (terminal (n+1)) s58 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[5]) l r (by decide)

theorem r261 {n xs ys} (l : Cover (terminal n) s42 xs) (r : Cover (terminal n) s167 ys) :
    Cover (terminal (n+1)) s54 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,2]) l r (by decide)

theorem r262 {n xs ys} (l : Cover (terminal n) s8 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s3 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r263 {n xs ys} (l : Cover (terminal n) s87 xs) (r : Cover (terminal n) s0 ys) :
    Cover (terminal (n+1)) s54 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r264 {n xs ys} (l : Cover (terminal n) s12 xs) (r : Cover (terminal n) s106 ys) :
    Cover (terminal (n+1)) s37 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,2]) l r (by decide)

theorem r265 {n xs ys} (l : Cover (terminal n) s9 xs) (r : Cover (terminal n) s106 ys) :
    Cover (terminal (n+1)) s3 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r266 {n xs ys} (l : Cover (terminal n) s15 xs) (r : Cover (terminal n) s15 ys) :
    Cover (terminal (n+1)) s102 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,5]) l r (by decide)

theorem r267 {n xs ys} (l : Cover (terminal n) s11 xs) (r : Cover (terminal n) s11 ys) :
    Cover (terminal (n+1)) s102 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,5]) l r (by decide)

theorem r268 {n xs ys} (l : Cover (terminal n) s28 xs) (r : Cover (terminal n) s34 ys) :
    Cover (terminal (n+1)) s97 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r269 {n xs ys} (l : Cover (terminal n) s10 xs) (r : Cover (terminal n) s17 ys) :
    Cover (terminal (n+1)) s92 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,6,5]) l r (by decide)

theorem r270 {n xs ys} (l : Cover (terminal n) s22 xs) (r : Cover (terminal n) s34 ys) :
    Cover (terminal (n+1)) s92 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r271 {n xs ys} (l : Cover (terminal n) s76 xs) (r : Cover (terminal n) s84 ys) :
    Cover (terminal (n+1)) s92 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,5]) l r (by decide)

theorem r272 {n xs ys} (l : Cover (terminal n) s61 xs) (r : Cover (terminal n) s68 ys) :
    Cover (terminal (n+1)) s92 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r273 {n xs ys} (l : Cover (terminal n) s12 xs) (r : Cover (terminal n) s16 ys) :
    Cover (terminal (n+1)) s97 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,6,5]) l r (by decide)

theorem r274 {n xs ys} (l : Cover (terminal n) s9 xs) (r : Cover (terminal n) s16 ys) :
    Cover (terminal (n+1)) s92 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,6,5]) l r (by decide)

theorem r275 {n xs ys} (l : Cover (terminal n) s13 xs) (r : Cover (terminal n) s0 ys) :
    Cover (terminal (n+1)) s7 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r276 {n xs ys} (l : Cover (terminal n) s34 xs) (r : Cover (terminal n) s165 ys) :
    Cover (terminal (n+1)) s54 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,2]) l r (by decide)

theorem r277 {n xs ys} (l : Cover (terminal n) s121 xs) (r : Cover (terminal n) s0 ys) :
    Cover (terminal (n+1)) s72 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r278 {n xs ys} (l : Cover (terminal n) s212 xs) (r : Cover (terminal n) s0 ys) :
    Cover (terminal (n+1)) s189 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r279 {n xs ys} (l : Cover (terminal n) s102 xs) (r : Cover (terminal n) s11 ys) :
    Cover (terminal (n+1)) s206 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,0,7,4,2,3,2,2]) l r (by decide)

theorem r280 {n xs ys} (l : Cover (terminal n) s69 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s46 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,6,5]) l r (by decide)

theorem r281 {n xs ys} (l : Cover (terminal n) s110 xs) (r : Cover (terminal n) s106 ys) :
    Cover (terminal (n+1)) s88 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2]) l r (by decide)

theorem r282 {n xs ys} (l : Cover (terminal n) s88 xs) (r : Cover (terminal n) s155 ys) :
    Cover (terminal (n+1)) s18 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,2]) l r (by decide)

theorem r283 {n xs ys} (l : Cover (terminal n) s178 xs) (r : Cover (terminal n) s0 ys) :
    Cover (terminal (n+1)) s148 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r284 {n xs ys} (l : Cover (terminal n) s96 xs) (r : Cover (terminal n) s43 ys) :
    Cover (terminal (n+1)) s68 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,6,5]) l r (by decide)

theorem r285 {n xs ys} (l : Cover (terminal n) s30 xs) (r : Cover (terminal n) s90 ys) :
    Cover (terminal (n+1)) s69 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,2]) l r (by decide)

theorem r286 {n xs ys} (l : Cover (terminal n) s155 xs) (r : Cover (terminal n) s155 ys) :
    Cover (terminal (n+1)) s201 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,2]) l r (by decide)

theorem r287 {n xs ys} (l : Cover (terminal n) s34 xs) (r : Cover (terminal n) s58 ys) :
    Cover (terminal (n+1)) s68 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,2]) l r (by decide)

theorem r288 {n xs ys} (l : Cover (terminal n) s35 xs) (r : Cover (terminal n) s59 ys) :
    Cover (terminal (n+1)) s68 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,2]) l r (by decide)

theorem r289 {n xs ys} (l : Cover (terminal n) s26 xs) (r : Cover (terminal n) s89 ys) :
    Cover (terminal (n+1)) s69 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,2]) l r (by decide)

theorem r290 {n xs ys} (l : Cover (terminal n) s211 xs) (r : Cover (terminal n) s211 ys) :
    Cover (terminal (n+1)) s201 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,2]) l r (by decide)

theorem r291 {n xs ys} (l : Cover (terminal n) s69 xs) (r : Cover (terminal n) s129 ys) :
    Cover (terminal (n+1)) s201 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,4,3,2,2,2]) l r (by decide)

theorem r292 {n xs ys} (l : Cover (terminal n) s206 xs) (r : Cover (terminal n) s206 ys) :
    Cover (terminal (n+1)) s201 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,2]) l r (by decide)

theorem r293 {n xs ys} (l : Cover (terminal n) s96 xs) (r : Cover (terminal n) s211 ys) :
    Cover (terminal (n+1)) s58 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r294 {n xs ys} (l : Cover (terminal n) s94 xs) (r : Cover (terminal n) s193 ys) :
    Cover (terminal (n+1)) s58 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[5]) l r (by decide)

theorem r295 {n xs ys} (l : Cover (terminal n) s85 xs) (r : Cover (terminal n) s103 ys) :
    Cover (terminal (n+1)) s69 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,2]) l r (by decide)

theorem r296 {n xs ys} (l : Cover (terminal n) s92 xs) (r : Cover (terminal n) s155 ys) :
    Cover (terminal (n+1)) s66 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,5]) l r (by decide)

theorem r297 {n xs ys} (l : Cover (terminal n) s104 xs) (r : Cover (terminal n) s206 ys) :
    Cover (terminal (n+1)) s66 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,5]) l r (by decide)

theorem r298 {n xs ys} (l : Cover (terminal n) s184 xs) (r : Cover (terminal n) s0 ys) :
    Cover (terminal (n+1)) s152 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r299 {n xs ys} (l : Cover (terminal n) s20 xs) (r : Cover (terminal n) s56 ys) :
    Cover (terminal (n+1)) s33 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,2]) l r (by decide)

theorem r300 {n xs ys} (l : Cover (terminal n) s88 xs) (r : Cover (terminal n) s56 ys) :
    Cover (terminal (n+1)) s33 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,3,2,2]) l r (by decide)

theorem r301 {n xs ys} (l : Cover (terminal n) s89 xs) (r : Cover (terminal n) s18 ys) :
    Cover (terminal (n+1)) s60 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,6,5]) l r (by decide)

theorem r302 {n xs ys} (l : Cover (terminal n) s21 xs) (r : Cover (terminal n) s33 ys) :
    Cover (terminal (n+1)) s92 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r303 {n xs ys} (l : Cover (terminal n) s95 xs) (r : Cover (terminal n) s206 ys) :
    Cover (terminal (n+1)) s18 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,3,2]) l r (by decide)

theorem r304 {n xs ys} (l : Cover (terminal n) s137 xs) (r : Cover (terminal n) s140 ys) :
    Cover (terminal (n+1)) s92 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,5]) l r (by decide)

theorem r305 {n xs ys} (l : Cover (terminal n) s63 xs) (r : Cover (terminal n) s70 ys) :
    Cover (terminal (n+1)) s92 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r306 {n xs ys} (l : Cover (terminal n) s23 xs) (r : Cover (terminal n) s35 ys) :
    Cover (terminal (n+1)) s92 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r307 {n xs ys} (l : Cover (terminal n) s26 xs) (r : Cover (terminal n) s26 ys) :
    Cover (terminal (n+1)) s102 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,3,5]) l r (by decide)

theorem r308 {n xs ys} (l : Cover (terminal n) s20 xs) (r : Cover (terminal n) s141 ys) :
    Cover (terminal (n+1)) s54 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,2]) l r (by decide)

theorem r309 {n xs ys} (l : Cover (terminal n) s56 xs) (r : Cover (terminal n) s148 ys) :
    Cover (terminal (n+1)) s54 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,2]) l r (by decide)

theorem r310 {n xs ys} (l : Cover (terminal n) s56 xs) (r : Cover (terminal n) s56 ys) :
    Cover (terminal (n+1)) s102 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,3,5]) l r (by decide)

theorem r311 {n xs ys} (l : Cover (terminal n) s68 xs) (r : Cover (terminal n) s198 ys) :
    Cover (terminal (n+1)) s54 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,2]) l r (by decide)

theorem r312 {n xs ys} (l : Cover (terminal n) s69 xs) (r : Cover (terminal n) s201 ys) :
    Cover (terminal (n+1)) s54 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,2]) l r (by decide)

theorem r313 {n xs ys} (l : Cover (terminal n) s33 xs) (r : Cover (terminal n) s162 ys) :
    Cover (terminal (n+1)) s54 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,2]) l r (by decide)

theorem r314 {n xs ys} (l : Cover (terminal n) s64 xs) (r : Cover (terminal n) s189 ys) :
    Cover (terminal (n+1)) s54 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,2]) l r (by decide)

theorem r315 {n xs ys} (l : Cover (terminal n) s50 xs) (r : Cover (terminal n) s182 ys) :
    Cover (terminal (n+1)) s54 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,2]) l r (by decide)

theorem r316 {n xs ys} (l : Cover (terminal n) s34 xs) (r : Cover (terminal n) s34 ys) :
    Cover (terminal (n+1)) s102 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r317 {n xs ys} (l : Cover (terminal n) s69 xs) (r : Cover (terminal n) s69 ys) :
    Cover (terminal (n+1)) s102 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r318 {n xs ys} (l : Cover (terminal n) s33 xs) (r : Cover (terminal n) s33 ys) :
    Cover (terminal (n+1)) s102 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r319 {n xs ys} (l : Cover (terminal n) s64 xs) (r : Cover (terminal n) s64 ys) :
    Cover (terminal (n+1)) s102 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,3,5]) l r (by decide)

end QUniform.Tracks.Data
