import QUniform.Tracks.Data.Shapes

namespace QUniform.Tracks.Data

theorem r512 {n xs ys} (l : Cover (terminal n) s92 xs) (r : Cover (terminal n) s3 ys) :
    Cover (terminal (n+1)) s206 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,0,7,4,2,3,2,2]) l r (by decide)

theorem r513 {n xs ys} (l : Cover (terminal n) s54 xs) (r : Cover (terminal n) s193 ys) :
    Cover (terminal (n+1)) s121 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[2]) l r (by decide)

theorem r514 {n xs ys} (l : Cover (terminal n) s11 xs) (r : Cover (terminal n) s11 ys) :
    Cover (terminal (n+1)) s96 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,6,5]) l r (by decide)

theorem r515 {n xs ys} (l : Cover (terminal n) s11 xs) (r : Cover (terminal n) s54 ys) :
    Cover (terminal (n+1)) s110 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2]) l r (by decide)

theorem r516 {n xs ys} (l : Cover (terminal n) s95 xs) (r : Cover (terminal n) s14 ys) :
    Cover (terminal (n+1)) s32 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,3,2,3,2]) l r (by decide)

theorem r517 {n xs ys} (l : Cover (terminal n) s123 xs) (r : Cover (terminal n) s123 ys) :
    Cover (terminal (n+1)) s96 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,3,5]) l r (by decide)

theorem r518 {n xs ys} (l : Cover (terminal n) s62 xs) (r : Cover (terminal n) s54 ys) :
    Cover (terminal (n+1)) s90 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2]) l r (by decide)

theorem r519 {n xs ys} (l : Cover (terminal n) s30 xs) (r : Cover (terminal n) s74 ys) :
    Cover (terminal (n+1)) s87 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,2,3,2]) l r (by decide)

theorem r520 {n xs ys} (l : Cover (terminal n) s20 xs) (r : Cover (terminal n) s39 ys) :
    Cover (terminal (n+1)) s87 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,2,3,2]) l r (by decide)

theorem r521 {n xs ys} (l : Cover (terminal n) s20 xs) (r : Cover (terminal n) s88 ys) :
    Cover (terminal (n+1)) s87 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,2,3,2]) l r (by decide)

theorem r522 {n xs ys} (l : Cover (terminal n) s78 xs) (r : Cover (terminal n) s86 ys) :
    Cover (terminal (n+1)) s92 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r523 {n xs ys} (l : Cover (terminal n) s46 xs) (r : Cover (terminal n) s86 ys) :
    Cover (terminal (n+1)) s35 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,5]) l r (by decide)

theorem r524 {n xs ys} (l : Cover (terminal n) s95 xs) (r : Cover (terminal n) s210 ys) :
    Cover (terminal (n+1)) s59 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[5]) l r (by decide)

theorem r525 {n xs ys} (l : Cover (terminal n) s37 xs) (r : Cover (terminal n) s121 ys) :
    Cover (terminal (n+1)) s35 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r526 {n xs ys} (l : Cover (terminal n) s96 xs) (r : Cover (terminal n) s214 ys) :
    Cover (terminal (n+1)) s59 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[5]) l r (by decide)

theorem r527 {n xs ys} (l : Cover (terminal n) s39 xs) (r : Cover (terminal n) s92 ys) :
    Cover (terminal (n+1)) s35 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,6,5,5]) l r (by decide)

theorem r528 {n xs ys} (l : Cover (terminal n) s42 xs) (r : Cover (terminal n) s69 ys) :
    Cover (terminal (n+1)) s35 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,5]) l r (by decide)

theorem r529 {n xs ys} (l : Cover (terminal n) s88 xs) (r : Cover (terminal n) s165 ys) :
    Cover (terminal (n+1)) s59 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,5]) l r (by decide)

theorem r530 {n xs ys} (l : Cover (terminal n) s76 xs) (r : Cover (terminal n) s72 ys) :
    Cover (terminal (n+1)) s89 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2]) l r (by decide)

theorem r531 {n xs ys} (l : Cover (terminal n) s20 xs) (r : Cover (terminal n) s18 ys) :
    Cover (terminal (n+1)) s89 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2]) l r (by decide)

theorem r532 {n xs ys} (l : Cover (terminal n) s198 xs) (r : Cover (terminal n) s106 ys) :
    Cover (terminal (n+1)) s178 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,2]) l r (by decide)

theorem r533 {n xs ys} (l : Cover (terminal n) s43 xs) (r : Cover (terminal n) s43 ys) :
    Cover (terminal (n+1)) s96 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r534 {n xs ys} (l : Cover (terminal n) s80 xs) (r : Cover (terminal n) s80 ys) :
    Cover (terminal (n+1)) s96 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r535 {n xs ys} (l : Cover (terminal n) s212 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s206 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,3,2]) l r (by decide)

theorem r536 {n xs ys} (l : Cover (terminal n) s27 xs) (r : Cover (terminal n) s27 ys) :
    Cover (terminal (n+1)) s96 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r537 {n xs ys} (l : Cover (terminal n) s26 xs) (r : Cover (terminal n) s26 ys) :
    Cover (terminal (n+1)) s96 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r538 {n xs ys} (l : Cover (terminal n) s80 xs) (r : Cover (terminal n) s72 ys) :
    Cover (terminal (n+1)) s94 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2]) l r (by decide)

theorem r539 {n xs ys} (l : Cover (terminal n) s26 xs) (r : Cover (terminal n) s18 ys) :
    Cover (terminal (n+1)) s94 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2]) l r (by decide)

theorem r540 {n xs ys} (l : Cover (terminal n) s22 xs) (r : Cover (terminal n) s19 ys) :
    Cover (terminal (n+1)) s103 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,3,5]) l r (by decide)

theorem r541 {n xs ys} (l : Cover (terminal n) s31 xs) (r : Cover (terminal n) s25 ys) :
    Cover (terminal (n+1)) s103 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,3,6,5]) l r (by decide)

theorem r542 {n xs ys} (l : Cover (terminal n) s50 xs) (r : Cover (terminal n) s115 ys) :
    Cover (terminal (n+1)) s33 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,6,5,6,5]) l r (by decide)

theorem r543 {n xs ys} (l : Cover (terminal n) s39 xs) (r : Cover (terminal n) s26 ys) :
    Cover (terminal (n+1)) s33 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,6,5]) l r (by decide)

theorem r544 {n xs ys} (l : Cover (terminal n) s77 xs) (r : Cover (terminal n) s65 ys) :
    Cover (terminal (n+1)) s33 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,2]) l r (by decide)

theorem r545 {n xs ys} (l : Cover (terminal n) s47 xs) (r : Cover (terminal n) s81 ys) :
    Cover (terminal (n+1)) s33 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,6,5]) l r (by decide)

theorem r546 {n xs ys} (l : Cover (terminal n) s82 xs) (r : Cover (terminal n) s210 ys) :
    Cover (terminal (n+1)) s137 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2]) l r (by decide)

theorem r547 {n xs ys} (l : Cover (terminal n) s31 xs) (r : Cover (terminal n) s75 ys) :
    Cover (terminal (n+1)) s140 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,6,5]) l r (by decide)

theorem r548 {n xs ys} (l : Cover (terminal n) s100 xs) (r : Cover (terminal n) s210 ys) :
    Cover (terminal (n+1)) s63 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[5]) l r (by decide)

theorem r549 {n xs ys} (l : Cover (terminal n) s95 xs) (r : Cover (terminal n) s78 ys) :
    Cover (terminal (n+1)) s70 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,6,5,5]) l r (by decide)

theorem r550 {n xs ys} (l : Cover (terminal n) s64 xs) (r : Cover (terminal n) s128 ys) :
    Cover (terminal (n+1)) s70 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,2]) l r (by decide)

theorem r551 {n xs ys} (l : Cover (terminal n) s87 xs) (r : Cover (terminal n) s121 ys) :
    Cover (terminal (n+1)) s70 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r552 {n xs ys} (l : Cover (terminal n) s95 xs) (r : Cover (terminal n) s48 ys) :
    Cover (terminal (n+1)) s70 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,5]) l r (by decide)

theorem r553 {n xs ys} (l : Cover (terminal n) s43 xs) (r : Cover (terminal n) s214 ys) :
    Cover (terminal (n+1)) s23 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[5]) l r (by decide)

theorem r554 {n xs ys} (l : Cover (terminal n) s42 xs) (r : Cover (terminal n) s212 ys) :
    Cover (terminal (n+1)) s23 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[5]) l r (by decide)

theorem r555 {n xs ys} (l : Cover (terminal n) s39 xs) (r : Cover (terminal n) s34 ys) :
    Cover (terminal (n+1)) s35 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,5]) l r (by decide)

theorem r556 {n xs ys} (l : Cover (terminal n) s99 xs) (r : Cover (terminal n) s54 ys) :
    Cover (terminal (n+1)) s60 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r557 {n xs ys} (l : Cover (terminal n) s89 xs) (r : Cover (terminal n) s56 ys) :
    Cover (terminal (n+1)) s87 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,3,2,2,3,2]) l r (by decide)

theorem r558 {n xs ys} (l : Cover (terminal n) s42 xs) (r : Cover (terminal n) s193 ys) :
    Cover (terminal (n+1)) s28 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,5]) l r (by decide)

theorem r559 {n xs ys} (l : Cover (terminal n) s39 xs) (r : Cover (terminal n) s155 ys) :
    Cover (terminal (n+1)) s28 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,5]) l r (by decide)

theorem r560 {n xs ys} (l : Cover (terminal n) s78 xs) (r : Cover (terminal n) s104 ys) :
    Cover (terminal (n+1)) s165 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,7,4,3,2,3,2,2]) l r (by decide)

theorem r561 {n xs ys} (l : Cover (terminal n) s151 xs) (r : Cover (terminal n) s57 ys) :
    Cover (terminal (n+1)) s176 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,7,4,2,2]) l r (by decide)

theorem r562 {n xs ys} (l : Cover (terminal n) s123 xs) (r : Cover (terminal n) s24 ys) :
    Cover (terminal (n+1)) s85 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,5]) l r (by decide)

theorem r563 {n xs ys} (l : Cover (terminal n) s165 xs) (r : Cover (terminal n) s89 ys) :
    Cover (terminal (n+1)) s209 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2]) l r (by decide)

theorem r564 {n xs ys} (l : Cover (terminal n) s210 xs) (r : Cover (terminal n) s100 ys) :
    Cover (terminal (n+1)) s209 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,3,2]) l r (by decide)

theorem r565 {n xs ys} (l : Cover (terminal n) s124 xs) (r : Cover (terminal n) s26 ys) :
    Cover (terminal (n+1)) s85 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,6,5]) l r (by decide)

theorem r566 {n xs ys} (l : Cover (terminal n) s172 xs) (r : Cover (terminal n) s43 ys) :
    Cover (terminal (n+1)) s179 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,3,2,3,6,5]) l r (by decide)

theorem r567 {n xs ys} (l : Cover (terminal n) s151 xs) (r : Cover (terminal n) s27 ys) :
    Cover (terminal (n+1)) s179 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,3,2,3,6,5]) l r (by decide)

theorem r568 {n xs ys} (l : Cover (terminal n) s195 xs) (r : Cover (terminal n) s100 ys) :
    Cover (terminal (n+1)) s179 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,3,6,5]) l r (by decide)

theorem r569 {n xs ys} (l : Cover (terminal n) s201 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s177 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r570 {n xs ys} (l : Cover (terminal n) s151 xs) (r : Cover (terminal n) s91 ys) :
    Cover (terminal (n+1)) s177 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,7,4,2,2]) l r (by decide)

theorem r571 {n xs ys} (l : Cover (terminal n) s201 xs) (r : Cover (terminal n) s54 ys) :
    Cover (terminal (n+1)) s176 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r572 {n xs ys} (l : Cover (terminal n) s60 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s39 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r573 {n xs ys} (l : Cover (terminal n) s94 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s88 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2]) l r (by decide)

theorem r574 {n xs ys} (l : Cover (terminal n) s20 xs) (r : Cover (terminal n) s26 ys) :
    Cover (terminal (n+1)) s91 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r575 {n xs ys} (l : Cover (terminal n) s214 xs) (r : Cover (terminal n) s211 ys) :
    Cover (terminal (n+1)) s210 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,3,2]) l r (by decide)

end QUniform.Tracks.Data
