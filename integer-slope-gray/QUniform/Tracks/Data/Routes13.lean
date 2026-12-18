import QUniform.Tracks.Data.Shapes

namespace QUniform.Tracks.Data

theorem r832 {n xs ys} (l : Cover (terminal n) s11 xs) (r : Cover (terminal n) s0 ys) :
    Cover (terminal (n+1)) s6 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

theorem r833 {n xs ys} (l : Cover (terminal n) s42 xs) (r : Cover (terminal n) s37 ys) :
    Cover (terminal (n+1)) s94 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2]) l r (by decide)

theorem r834 {n xs ys} (l : Cover (terminal n) s128 xs) (r : Cover (terminal n) s210 ys) :
    Cover (terminal (n+1)) s79 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[5]) l r (by decide)

theorem r835 {n xs ys} (l : Cover (terminal n) s165 xs) (r : Cover (terminal n) s34 ys) :
    Cover (terminal (n+1)) s212 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,2,3,2]) l r (by decide)

theorem r836 {n xs ys} (l : Cover (terminal n) s95 xs) (r : Cover (terminal n) s84 ys) :
    Cover (terminal (n+1)) s124 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r837 {n xs ys} (l : Cover (terminal n) s110 xs) (r : Cover (terminal n) s68 ys) :
    Cover (terminal (n+1)) s124 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,3,2,6,5]) l r (by decide)

theorem r838 {n xs ys} (l : Cover (terminal n) s107 xs) (r : Cover (terminal n) s33 ys) :
    Cover (terminal (n+1)) s124 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,3,2,3,6,5]) l r (by decide)

theorem r839 {n xs ys} (l : Cover (terminal n) s22 xs) (r : Cover (terminal n) s124 ys) :
    Cover (terminal (n+1)) s124 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r840 {n xs ys} (l : Cover (terminal n) s23 xs) (r : Cover (terminal n) s135 ys) :
    Cover (terminal (n+1)) s124 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r841 {n xs ys} (l : Cover (terminal n) s116 xs) (r : Cover (terminal n) s16 ys) :
    Cover (terminal (n+1)) s177 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,4,5,6,5]) l r (by decide)

theorem r842 {n xs ys} (l : Cover (terminal n) s48 xs) (r : Cover (terminal n) s72 ys) :
    Cover (terminal (n+1)) s30 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,6,5]) l r (by decide)

theorem r843 {n xs ys} (l : Cover (terminal n) s64 xs) (r : Cover (terminal n) s86 ys) :
    Cover (terminal (n+1)) s52 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,5]) l r (by decide)

theorem r844 {n xs ys} (l : Cover (terminal n) s196 xs) (r : Cover (terminal n) s198 ys) :
    Cover (terminal (n+1)) s168 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,6,5]) l r (by decide)

theorem r845 {n xs ys} (l : Cover (terminal n) s20 xs) (r : Cover (terminal n) s3 ys) :
    Cover (terminal (n+1)) s32 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,2]) l r (by decide)

theorem r846 {n xs ys} (l : Cover (terminal n) s46 xs) (r : Cover (terminal n) s76 ys) :
    Cover (terminal (n+1)) s129 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,6,5]) l r (by decide)

theorem r847 {n xs ys} (l : Cover (terminal n) s33 xs) (r : Cover (terminal n) s109 ys) :
    Cover (terminal (n+1)) s129 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r848 {n xs ys} (l : Cover (terminal n) s50 xs) (r : Cover (terminal n) s111 ys) :
    Cover (terminal (n+1)) s129 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r849 {n xs ys} (l : Cover (terminal n) s69 xs) (r : Cover (terminal n) s212 ys) :
    Cover (terminal (n+1)) s44 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r850 {n xs ys} (l : Cover (terminal n) s9 xs) (r : Cover (terminal n) s110 ys) :
    Cover (terminal (n+1)) s16 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,6,5,5]) l r (by decide)

theorem r851 {n xs ys} (l : Cover (terminal n) s9 xs) (r : Cover (terminal n) s43 ys) :
    Cover (terminal (n+1)) s16 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,6,5]) l r (by decide)

theorem r852 {n xs ys} (l : Cover (terminal n) s68 xs) (r : Cover (terminal n) s214 ys) :
    Cover (terminal (n+1)) s45 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[5]) l r (by decide)

theorem r853 {n xs ys} (l : Cover (terminal n) s54 xs) (r : Cover (terminal n) s13 ys) :
    Cover (terminal (n+1)) s213 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,2,2]) l r (by decide)

theorem r854 {n xs ys} (l : Cover (terminal n) s128 xs) (r : Cover (terminal n) s86 ys) :
    Cover (terminal (n+1)) s126 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,3,2,6,5]) l r (by decide)

theorem r855 {n xs ys} (l : Cover (terminal n) s51 xs) (r : Cover (terminal n) s8 ys) :
    Cover (terminal (n+1)) s84 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,2]) l r (by decide)

theorem r856 {n xs ys} (l : Cover (terminal n) s129 xs) (r : Cover (terminal n) s54 ys) :
    Cover (terminal (n+1)) s189 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,0,4,3,2,2]) l r (by decide)

theorem r857 {n xs ys} (l : Cover (terminal n) s85 xs) (r : Cover (terminal n) s114 ys) :
    Cover (terminal (n+1)) s115 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,3,2,6,5]) l r (by decide)

theorem r858 {n xs ys} (l : Cover (terminal n) s121 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s210 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,2]) l r (by decide)

theorem r859 {n xs ys} (l : Cover (terminal n) s9 xs) (r : Cover (terminal n) s211 ys) :
    Cover (terminal (n+1)) s5 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r860 {n xs ys} (l : Cover (terminal n) s106 xs) (r : Cover (terminal n) s211 ys) :
    Cover (terminal (n+1)) s121 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,2]) l r (by decide)

theorem r861 {n xs ys} (l : Cover (terminal n) s21 xs) (r : Cover (terminal n) s108 ys) :
    Cover (terminal (n+1)) s109 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r862 {n xs ys} (l : Cover (terminal n) s88 xs) (r : Cover (terminal n) s32 ys) :
    Cover (terminal (n+1)) s124 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,6,5]) l r (by decide)

theorem r863 {n xs ys} (l : Cover (terminal n) s45 xs) (r : Cover (terminal n) s138 ys) :
    Cover (terminal (n+1)) s126 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r864 {n xs ys} (l : Cover (terminal n) s97 xs) (r : Cover (terminal n) s42 ys) :
    Cover (terminal (n+1)) s117 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,3,2,3,6,5]) l r (by decide)

theorem r865 {n xs ys} (l : Cover (terminal n) s92 xs) (r : Cover (terminal n) s26 ys) :
    Cover (terminal (n+1)) s117 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,3,2,3,6,5]) l r (by decide)

theorem r866 {n xs ys} (l : Cover (terminal n) s34 xs) (r : Cover (terminal n) s89 ys) :
    Cover (terminal (n+1)) s117 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,6,5]) l r (by decide)

theorem r867 {n xs ys} (l : Cover (terminal n) s80 xs) (r : Cover (terminal n) s100 ys) :
    Cover (terminal (n+1)) s111 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,3,2,6,5]) l r (by decide)

theorem r868 {n xs ys} (l : Cover (terminal n) s100 xs) (r : Cover (terminal n) s80 ys) :
    Cover (terminal (n+1)) s111 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,3,2,6,5]) l r (by decide)

theorem r869 {n xs ys} (l : Cover (terminal n) s110 xs) (r : Cover (terminal n) s43 ys) :
    Cover (terminal (n+1)) s111 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,3,2,3,6,5]) l r (by decide)

theorem r870 {n xs ys} (l : Cover (terminal n) s102 xs) (r : Cover (terminal n) s129 ys) :
    Cover (terminal (n+1)) s111 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,3,2,6,5]) l r (by decide)

theorem r871 {n xs ys} (l : Cover (terminal n) s28 xs) (r : Cover (terminal n) s123 ys) :
    Cover (terminal (n+1)) s111 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r872 {n xs ys} (l : Cover (terminal n) s27 xs) (r : Cover (terminal n) s108 ys) :
    Cover (terminal (n+1)) s111 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r873 {n xs ys} (l : Cover (terminal n) s101 xs) (r : Cover (terminal n) s115 ys) :
    Cover (terminal (n+1)) s111 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,3,2,6,5]) l r (by decide)

theorem r874 {n xs ys} (l : Cover (terminal n) s183 xs) (r : Cover (terminal n) s106 ys) :
    Cover (terminal (n+1)) s157 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2]) l r (by decide)

theorem r875 {n xs ys} (l : Cover (terminal n) s143 xs) (r : Cover (terminal n) s30 ys) :
    Cover (terminal (n+1)) s159 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,3,2,3,5]) l r (by decide)

theorem r876 {n xs ys} (l : Cover (terminal n) s144 xs) (r : Cover (terminal n) s27 ys) :
    Cover (terminal (n+1)) s158 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,3,2,6,5]) l r (by decide)

theorem r877 {n xs ys} (l : Cover (terminal n) s183 xs) (r : Cover (terminal n) s116 ys) :
    Cover (terminal (n+1)) s158 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,6,5]) l r (by decide)

theorem r878 {n xs ys} (l : Cover (terminal n) s87 xs) (r : Cover (terminal n) s129 ys) :
    Cover (terminal (n+1)) s120 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2]) l r (by decide)

theorem r879 {n xs ys} (l : Cover (terminal n) s18 xs) (r : Cover (terminal n) s123 ys) :
    Cover (terminal (n+1)) s120 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2]) l r (by decide)

theorem r880 {n xs ys} (l : Cover (terminal n) s206 xs) (r : Cover (terminal n) s66 ys) :
    Cover (terminal (n+1)) s205 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2]) l r (by decide)

theorem r881 {n xs ys} (l : Cover (terminal n) s52 xs) (r : Cover (terminal n) s139 ys) :
    Cover (terminal (n+1)) s33 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,6,5,6,5]) l r (by decide)

theorem r882 {n xs ys} (l : Cover (terminal n) s23 xs) (r : Cover (terminal n) s59 ys) :
    Cover (terminal (n+1)) s33 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,2]) l r (by decide)

theorem r883 {n xs ys} (l : Cover (terminal n) s45 xs) (r : Cover (terminal n) s70 ys) :
    Cover (terminal (n+1)) s34 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,6,5]) l r (by decide)

theorem r884 {n xs ys} (l : Cover (terminal n) s23 xs) (r : Cover (terminal n) s93 ys) :
    Cover (terminal (n+1)) s34 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,2]) l r (by decide)

theorem r885 {n xs ys} (l : Cover (terminal n) s161 xs) (r : Cover (terminal n) s108 ys) :
    Cover (terminal (n+1)) s199 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,7,4,2,3,6,5]) l r (by decide)

theorem r886 {n xs ys} (l : Cover (terminal n) s20 xs) (r : Cover (terminal n) s89 ys) :
    Cover (terminal (n+1)) s109 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r887 {n xs ys} (l : Cover (terminal n) s78 xs) (r : Cover (terminal n) s131 ys) :
    Cover (terminal (n+1)) s124 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r888 {n xs ys} (l : Cover (terminal n) s76 xs) (r : Cover (terminal n) s210 ys) :
    Cover (terminal (n+1)) s134 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2]) l r (by decide)

theorem r889 {n xs ys} (l : Cover (terminal n) s111 xs) (r : Cover (terminal n) s214 ys) :
    Cover (terminal (n+1)) s134 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2]) l r (by decide)

theorem r890 {n xs ys} (l : Cover (terminal n) s20 xs) (r : Cover (terminal n) s165 ys) :
    Cover (terminal (n+1)) s134 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2]) l r (by decide)

theorem r891 {n xs ys} (l : Cover (terminal n) s185 xs) (r : Cover (terminal n) s106 ys) :
    Cover (terminal (n+1)) s153 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r892 {n xs ys} (l : Cover (terminal n) s100 xs) (r : Cover (terminal n) s104 ys) :
    Cover (terminal (n+1)) s98 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,5]) l r (by decide)

theorem r893 {n xs ys} (l : Cover (terminal n) s27 xs) (r : Cover (terminal n) s36 ys) :
    Cover (terminal (n+1)) s98 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,5]) l r (by decide)

theorem r894 {n xs ys} (l : Cover (terminal n) s80 xs) (r : Cover (terminal n) s86 ys) :
    Cover (terminal (n+1)) s98 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,5]) l r (by decide)

theorem r895 {n xs ys} (l : Cover (terminal n) s26 xs) (r : Cover (terminal n) s34 ys) :
    Cover (terminal (n+1)) s98 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,5]) l r (by decide)

end QUniform.Tracks.Data
