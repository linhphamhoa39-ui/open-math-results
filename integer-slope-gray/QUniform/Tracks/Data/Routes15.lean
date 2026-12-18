import QUniform.Tracks.Data.Shapes

namespace QUniform.Tracks.Data

theorem r960 {n xs ys} (l : Cover (terminal n) s18 xs) (r : Cover (terminal n) s2 ys) :
    Cover (terminal (n+1)) s211 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,2,2]) l r (by decide)

theorem r961 {n xs ys} (l : Cover (terminal n) s116 xs) (r : Cover (terminal n) s12 ys) :
    Cover (terminal (n+1)) s176 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,4,5,6,5]) l r (by decide)

end QUniform.Tracks.Data
