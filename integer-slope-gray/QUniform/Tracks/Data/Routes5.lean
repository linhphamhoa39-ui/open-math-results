import QUniform.Tracks.Data.Shapes

namespace QUniform.Tracks.Data

theorem r320 {n xs ys} (l : Cover (terminal n) s68 xs) (r : Cover (terminal n) s68 ys) :
    Cover (terminal (n+1)) s102 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r321 {n xs ys} (l : Cover (terminal n) s26 xs) (r : Cover (terminal n) s56 ys) :
    Cover (terminal (n+1)) s87 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,2,3,2]) l r (by decide)

theorem r322 {n xs ys} (l : Cover (terminal n) s42 xs) (r : Cover (terminal n) s42 ys) :
    Cover (terminal (n+1)) s96 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r323 {n xs ys} (l : Cover (terminal n) s28 xs) (r : Cover (terminal n) s18 ys) :
    Cover (terminal (n+1)) s95 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2]) l r (by decide)

theorem r324 {n xs ys} (l : Cover (terminal n) s102 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s95 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2]) l r (by decide)

theorem r325 {n xs ys} (l : Cover (terminal n) s26 xs) (r : Cover (terminal n) s56 ys) :
    Cover (terminal (n+1)) s50 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,2]) l r (by decide)

theorem r326 {n xs ys} (l : Cover (terminal n) s95 xs) (r : Cover (terminal n) s72 ys) :
    Cover (terminal (n+1)) s148 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,4,3,2,2]) l r (by decide)

theorem r327 {n xs ys} (l : Cover (terminal n) s165 xs) (r : Cover (terminal n) s18 ys) :
    Cover (terminal (n+1)) s206 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,3,2]) l r (by decide)

theorem r328 {n xs ys} (l : Cover (terminal n) s197 xs) (r : Cover (terminal n) s70 ys) :
    Cover (terminal (n+1)) s206 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,7,4,3,2,3,2,3,2]) l r (by decide)

theorem r329 {n xs ys} (l : Cover (terminal n) s159 xs) (r : Cover (terminal n) s26 ys) :
    Cover (terminal (n+1)) s206 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,0,7,4,2,3,2,3,2]) l r (by decide)

theorem r330 {n xs ys} (l : Cover (terminal n) s150 xs) (r : Cover (terminal n) s26 ys) :
    Cover (terminal (n+1)) s206 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,0,7,4,3,2,3,2,3,2]) l r (by decide)

theorem r331 {n xs ys} (l : Cover (terminal n) s150 xs) (r : Cover (terminal n) s56 ys) :
    Cover (terminal (n+1)) s206 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,0,7,4,3,2,2,3,2]) l r (by decide)

theorem r332 {n xs ys} (l : Cover (terminal n) s34 xs) (r : Cover (terminal n) s56 ys) :
    Cover (terminal (n+1)) s85 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,2]) l r (by decide)

theorem r333 {n xs ys} (l : Cover (terminal n) s92 xs) (r : Cover (terminal n) s56 ys) :
    Cover (terminal (n+1)) s85 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,3,2,2]) l r (by decide)

theorem r334 {n xs ys} (l : Cover (terminal n) s86 xs) (r : Cover (terminal n) s64 ys) :
    Cover (terminal (n+1)) s85 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,2]) l r (by decide)

theorem r335 {n xs ys} (l : Cover (terminal n) s121 xs) (r : Cover (terminal n) s54 ys) :
    Cover (terminal (n+1)) s85 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r336 {n xs ys} (l : Cover (terminal n) s51 xs) (r : Cover (terminal n) s60 ys) :
    Cover (terminal (n+1)) s85 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,2]) l r (by decide)

theorem r337 {n xs ys} (l : Cover (terminal n) s88 xs) (r : Cover (terminal n) s18 ys) :
    Cover (terminal (n+1)) s56 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,6,5]) l r (by decide)

theorem r338 {n xs ys} (l : Cover (terminal n) s176 xs) (r : Cover (terminal n) s85 ys) :
    Cover (terminal (n+1)) s159 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r339 {n xs ys} (l : Cover (terminal n) s175 xs) (r : Cover (terminal n) s85 ys) :
    Cover (terminal (n+1)) s156 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r340 {n xs ys} (l : Cover (terminal n) s28 xs) (r : Cover (terminal n) s26 ys) :
    Cover (terminal (n+1)) s104 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,3,5]) l r (by decide)

theorem r341 {n xs ys} (l : Cover (terminal n) s58 xs) (r : Cover (terminal n) s56 ys) :
    Cover (terminal (n+1)) s104 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,3,5]) l r (by decide)

theorem r342 {n xs ys} (l : Cover (terminal n) s36 xs) (r : Cover (terminal n) s33 ys) :
    Cover (terminal (n+1)) s104 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,3,6,5]) l r (by decide)

theorem r343 {n xs ys} (l : Cover (terminal n) s66 xs) (r : Cover (terminal n) s64 ys) :
    Cover (terminal (n+1)) s104 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,3,5]) l r (by decide)

theorem r344 {n xs ys} (l : Cover (terminal n) s85 xs) (r : Cover (terminal n) s85 ys) :
    Cover (terminal (n+1)) s102 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r345 {n xs ys} (l : Cover (terminal n) s77 xs) (r : Cover (terminal n) s85 ys) :
    Cover (terminal (n+1)) s92 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r346 {n xs ys} (l : Cover (terminal n) s209 xs) (r : Cover (terminal n) s85 ys) :
    Cover (terminal (n+1)) s191 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,4,5,6,5]) l r (by decide)

theorem r347 {n xs ys} (l : Cover (terminal n) s86 xs) (r : Cover (terminal n) s104 ys) :
    Cover (terminal (n+1)) s69 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,2]) l r (by decide)

theorem r348 {n xs ys} (l : Cover (terminal n) s206 xs) (r : Cover (terminal n) s86 ys) :
    Cover (terminal (n+1)) s197 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,3,2]) l r (by decide)

theorem r349 {n xs ys} (l : Cover (terminal n) s181 xs) (r : Cover (terminal n) s119 ys) :
    Cover (terminal (n+1)) s150 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,6,5]) l r (by decide)

theorem r350 {n xs ys} (l : Cover (terminal n) s179 xs) (r : Cover (terminal n) s85 ys) :
    Cover (terminal (n+1)) s150 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,6,5]) l r (by decide)

theorem r351 {n xs ys} (l : Cover (terminal n) s177 xs) (r : Cover (terminal n) s104 ys) :
    Cover (terminal (n+1)) s150 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,2]) l r (by decide)

theorem r352 {n xs ys} (l : Cover (terminal n) s60 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s149 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,3,5]) l r (by decide)

theorem r353 {n xs ys} (l : Cover (terminal n) s178 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s150 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r354 {n xs ys} (l : Cover (terminal n) s141 xs) (r : Cover (terminal n) s18 ys) :
    Cover (terminal (n+1)) s155 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,3,2]) l r (by decide)

theorem r355 {n xs ys} (l : Cover (terminal n) s40 xs) (r : Cover (terminal n) s39 ys) :
    Cover (terminal (n+1)) s104 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,3,5]) l r (by decide)

theorem r356 {n xs ys} (l : Cover (terminal n) s123 xs) (r : Cover (terminal n) s26 ys) :
    Cover (terminal (n+1)) s86 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,5]) l r (by decide)

theorem r357 {n xs ys} (l : Cover (terminal n) s22 xs) (r : Cover (terminal n) s88 ys) :
    Cover (terminal (n+1)) s86 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,2]) l r (by decide)

theorem r358 {n xs ys} (l : Cover (terminal n) s128 xs) (r : Cover (terminal n) s64 ys) :
    Cover (terminal (n+1)) s86 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,5]) l r (by decide)

theorem r359 {n xs ys} (l : Cover (terminal n) s123 xs) (r : Cover (terminal n) s56 ys) :
    Cover (terminal (n+1)) s86 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,6,5,5]) l r (by decide)

theorem r360 {n xs ys} (l : Cover (terminal n) s28 xs) (r : Cover (terminal n) s89 ys) :
    Cover (terminal (n+1)) s86 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,2]) l r (by decide)

theorem r361 {n xs ys} (l : Cover (terminal n) s121 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s86 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r362 {n xs ys} (l : Cover (terminal n) s36 xs) (r : Cover (terminal n) s91 ys) :
    Cover (terminal (n+1)) s86 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,2]) l r (by decide)

theorem r363 {n xs ys} (l : Cover (terminal n) s121 xs) (r : Cover (terminal n) s54 ys) :
    Cover (terminal (n+1)) s208 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,2]) l r (by decide)

theorem r364 {n xs ys} (l : Cover (terminal n) s161 xs) (r : Cover (terminal n) s33 ys) :
    Cover (terminal (n+1)) s206 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,0,7,4,3,2,3,2,3,2]) l r (by decide)

theorem r365 {n xs ys} (l : Cover (terminal n) s184 xs) (r : Cover (terminal n) s37 ys) :
    Cover (terminal (n+1)) s206 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,3,2]) l r (by decide)

theorem r366 {n xs ys} (l : Cover (terminal n) s181 xs) (r : Cover (terminal n) s50 ys) :
    Cover (terminal (n+1)) s206 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,0,7,4,3,2,3,2,3,2]) l r (by decide)

theorem r367 {n xs ys} (l : Cover (terminal n) s155 xs) (r : Cover (terminal n) s89 ys) :
    Cover (terminal (n+1)) s211 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,3,2,2]) l r (by decide)

theorem r368 {n xs ys} (l : Cover (terminal n) s37 xs) (r : Cover (terminal n) s0 ys) :
    Cover (terminal (n+1)) s18 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r369 {n xs ys} (l : Cover (terminal n) s142 xs) (r : Cover (terminal n) s148 ys) :
    Cover (terminal (n+1)) s152 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2,2]) l r (by decide)

theorem r370 {n xs ys} (l : Cover (terminal n) s126 xs) (r : Cover (terminal n) s0 ys) :
    Cover (terminal (n+1)) s73 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r371 {n xs ys} (l : Cover (terminal n) s69 xs) (r : Cover (terminal n) s0 ys) :
    Cover (terminal (n+1)) s41 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r372 {n xs ys} (l : Cover (terminal n) s50 xs) (r : Cover (terminal n) s106 ys) :
    Cover (terminal (n+1)) s26 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r373 {n xs ys} (l : Cover (terminal n) s46 xs) (r : Cover (terminal n) s189 ys) :
    Cover (terminal (n+1)) s27 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,6,5]) l r (by decide)

theorem r374 {n xs ys} (l : Cover (terminal n) s37 xs) (r : Cover (terminal n) s54 ys) :
    Cover (terminal (n+1)) s162 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,2]) l r (by decide)

theorem r375 {n xs ys} (l : Cover (terminal n) s23 xs) (r : Cover (terminal n) s59 ys) :
    Cover (terminal (n+1)) s162 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,7,4,3,2,3,2,2]) l r (by decide)

theorem r376 {n xs ys} (l : Cover (terminal n) s124 xs) (r : Cover (terminal n) s148 ys) :
    Cover (terminal (n+1)) s81 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,5]) l r (by decide)

theorem r377 {n xs ys} (l : Cover (terminal n) s131 xs) (r : Cover (terminal n) s72 ys) :
    Cover (terminal (n+1)) s80 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,6,5]) l r (by decide)

theorem r378 {n xs ys} (l : Cover (terminal n) s46 xs) (r : Cover (terminal n) s72 ys) :
    Cover (terminal (n+1)) s26 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,6,5]) l r (by decide)

theorem r379 {n xs ys} (l : Cover (terminal n) s171 xs) (r : Cover (terminal n) s60 ys) :
    Cover (terminal (n+1)) s176 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,7,4,2,2]) l r (by decide)

theorem r380 {n xs ys} (l : Cover (terminal n) s34 xs) (r : Cover (terminal n) s148 ys) :
    Cover (terminal (n+1)) s114 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2]) l r (by decide)

theorem r381 {n xs ys} (l : Cover (terminal n) s50 xs) (r : Cover (terminal n) s198 ys) :
    Cover (terminal (n+1)) s27 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r382 {n xs ys} (l : Cover (terminal n) s52 xs) (r : Cover (terminal n) s204 ys) :
    Cover (terminal (n+1)) s27 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r383 {n xs ys} (l : Cover (terminal n) s39 xs) (r : Cover (terminal n) s148 ys) :
    Cover (terminal (n+1)) s27 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,5]) l r (by decide)

end QUniform.Tracks.Data
