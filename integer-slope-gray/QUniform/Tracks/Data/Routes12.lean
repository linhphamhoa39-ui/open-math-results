import QUniform.Tracks.Data.Shapes

namespace QUniform.Tracks.Data

theorem r768 {n xs ys} (l : Cover (terminal n) s16 xs) (r : Cover (terminal n) s16 ys) :
    Cover (terminal (n+1)) s102 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,6,5]) l r (by decide)

theorem r769 {n xs ys} (l : Cover (terminal n) s194 xs) (r : Cover (terminal n) s85 ys) :
    Cover (terminal (n+1)) s171 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,6,5]) l r (by decide)

theorem r770 {n xs ys} (l : Cover (terminal n) s115 xs) (r : Cover (terminal n) s16 ys) :
    Cover (terminal (n+1)) s171 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,4,5,6,5]) l r (by decide)

theorem r771 {n xs ys} (l : Cover (terminal n) s69 xs) (r : Cover (terminal n) s102 ys) :
    Cover (terminal (n+1)) s50 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,6,5]) l r (by decide)

theorem r772 {n xs ys} (l : Cover (terminal n) s69 xs) (r : Cover (terminal n) s129 ys) :
    Cover (terminal (n+1)) s50 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,6,5,6,5]) l r (by decide)

theorem r773 {n xs ys} (l : Cover (terminal n) s42 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s20 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r774 {n xs ys} (l : Cover (terminal n) s11 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s125 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2]) l r (by decide)

theorem r775 {n xs ys} (l : Cover (terminal n) s131 xs) (r : Cover (terminal n) s82 ys) :
    Cover (terminal (n+1)) s115 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,3,2,3,6,5]) l r (by decide)

theorem r776 {n xs ys} (l : Cover (terminal n) s86 xs) (r : Cover (terminal n) s128 ys) :
    Cover (terminal (n+1)) s115 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,3,2,6,5]) l r (by decide)

theorem r777 {n xs ys} (l : Cover (terminal n) s50 xs) (r : Cover (terminal n) s110 ys) :
    Cover (terminal (n+1)) s115 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r778 {n xs ys} (l : Cover (terminal n) s87 xs) (r : Cover (terminal n) s15 ys) :
    Cover (terminal (n+1)) s132 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2]) l r (by decide)

theorem r779 {n xs ys} (l : Cover (terminal n) s69 xs) (r : Cover (terminal n) s127 ys) :
    Cover (terminal (n+1)) s115 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r780 {n xs ys} (l : Cover (terminal n) s84 xs) (r : Cover (terminal n) s100 ys) :
    Cover (terminal (n+1)) s115 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,3,2,6,5]) l r (by decide)

theorem r781 {n xs ys} (l : Cover (terminal n) s84 xs) (r : Cover (terminal n) s189 ys) :
    Cover (terminal (n+1)) s113 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2]) l r (by decide)

theorem r782 {n xs ys} (l : Cover (terminal n) s84 xs) (r : Cover (terminal n) s206 ys) :
    Cover (terminal (n+1)) s127 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2]) l r (by decide)

theorem r783 {n xs ys} (l : Cover (terminal n) s94 xs) (r : Cover (terminal n) s60 ys) :
    Cover (terminal (n+1)) s69 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,6,5,5]) l r (by decide)

theorem r784 {n xs ys} (l : Cover (terminal n) s174 xs) (r : Cover (terminal n) s78 ys) :
    Cover (terminal (n+1)) s213 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,3,2,2]) l r (by decide)

theorem r785 {n xs ys} (l : Cover (terminal n) s101 xs) (r : Cover (terminal n) s211 ys) :
    Cover (terminal (n+1)) s62 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r786 {n xs ys} (l : Cover (terminal n) s18 xs) (r : Cover (terminal n) s5 ys) :
    Cover (terminal (n+1)) s213 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,2,2]) l r (by decide)

theorem r787 {n xs ys} (l : Cover (terminal n) s11 xs) (r : Cover (terminal n) s121 ys) :
    Cover (terminal (n+1)) s136 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2]) l r (by decide)

theorem r788 {n xs ys} (l : Cover (terminal n) s80 xs) (r : Cover (terminal n) s210 ys) :
    Cover (terminal (n+1)) s136 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2]) l r (by decide)

theorem r789 {n xs ys} (l : Cover (terminal n) s94 xs) (r : Cover (terminal n) s54 ys) :
    Cover (terminal (n+1)) s56 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r790 {n xs ys} (l : Cover (terminal n) s21 xs) (r : Cover (terminal n) s109 ys) :
    Cover (terminal (n+1)) s124 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r791 {n xs ys} (l : Cover (terminal n) s96 xs) (r : Cover (terminal n) s118 ys) :
    Cover (terminal (n+1)) s124 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r792 {n xs ys} (l : Cover (terminal n) s126 xs) (r : Cover (terminal n) s167 ys) :
    Cover (terminal (n+1)) s81 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,5]) l r (by decide)

theorem r793 {n xs ys} (l : Cover (terminal n) s62 xs) (r : Cover (terminal n) s167 ys) :
    Cover (terminal (n+1)) s47 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,5]) l r (by decide)

theorem r794 {n xs ys} (l : Cover (terminal n) s15 xs) (r : Cover (terminal n) s1 ys) :
    Cover (terminal (n+1)) s99 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2]) l r (by decide)

theorem r795 {n xs ys} (l : Cover (terminal n) s66 xs) (r : Cover (terminal n) s86 ys) :
    Cover (terminal (n+1)) s51 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,6,5]) l r (by decide)

theorem r796 {n xs ys} (l : Cover (terminal n) s34 xs) (r : Cover (terminal n) s3 ys) :
    Cover (terminal (n+1)) s206 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,0,7,4,3,2,3,2,2]) l r (by decide)

theorem r797 {n xs ys} (l : Cover (terminal n) s80 xs) (r : Cover (terminal n) s84 ys) :
    Cover (terminal (n+1)) s97 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2,5]) l r (by decide)

theorem r798 {n xs ys} (l : Cover (terminal n) s64 xs) (r : Cover (terminal n) s84 ys) :
    Cover (terminal (n+1)) s51 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,5]) l r (by decide)

theorem r799 {n xs ys} (l : Cover (terminal n) s132 xs) (r : Cover (terminal n) s212 ys) :
    Cover (terminal (n+1)) s127 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2]) l r (by decide)

theorem r800 {n xs ys} (l : Cover (terminal n) s111 xs) (r : Cover (terminal n) s211 ys) :
    Cover (terminal (n+1)) s123 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2]) l r (by decide)

theorem r801 {n xs ys} (l : Cover (terminal n) s60 xs) (r : Cover (terminal n) s193 ys) :
    Cover (terminal (n+1)) s123 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2]) l r (by decide)

theorem r802 {n xs ys} (l : Cover (terminal n) s30 xs) (r : Cover (terminal n) s157 ys) :
    Cover (terminal (n+1)) s130 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,3,6,5]) l r (by decide)

theorem r803 {n xs ys} (l : Cover (terminal n) s34 xs) (r : Cover (terminal n) s159 ys) :
    Cover (terminal (n+1)) s130 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,6,5]) l r (by decide)

theorem r804 {n xs ys} (l : Cover (terminal n) s33 xs) (r : Cover (terminal n) s158 ys) :
    Cover (terminal (n+1)) s130 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,6,5]) l r (by decide)

theorem r805 {n xs ys} (l : Cover (terminal n) s86 xs) (r : Cover (terminal n) s202 ys) :
    Cover (terminal (n+1)) s130 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r806 {n xs ys} (l : Cover (terminal n) s120 xs) (r : Cover (terminal n) s205 ys) :
    Cover (terminal (n+1)) s130 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,3,2,6,5]) l r (by decide)

theorem r807 {n xs ys} (l : Cover (terminal n) s85 xs) (r : Cover (terminal n) s199 ys) :
    Cover (terminal (n+1)) s130 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r808 {n xs ys} (l : Cover (terminal n) s124 xs) (r : Cover (terminal n) s18 ys) :
    Cover (terminal (n+1)) s189 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[1,0,4,3,2,2]) l r (by decide)

theorem r809 {n xs ys} (l : Cover (terminal n) s35 xs) (r : Cover (terminal n) s134 ys) :
    Cover (terminal (n+1)) s115 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,6,5]) l r (by decide)

theorem r810 {n xs ys} (l : Cover (terminal n) s64 xs) (r : Cover (terminal n) s206 ys) :
    Cover (terminal (n+1)) s44 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[3,5]) l r (by decide)

theorem r811 {n xs ys} (l : Cover (terminal n) s65 xs) (r : Cover (terminal n) s85 ys) :
    Cover (terminal (n+1)) s51 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,6,5]) l r (by decide)

theorem r812 {n xs ys} (l : Cover (terminal n) s15 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s127 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2]) l r (by decide)

theorem r813 {n xs ys} (l : Cover (terminal n) s8 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s123 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2]) l r (by decide)

theorem r814 {n xs ys} (l : Cover (terminal n) s110 xs) (r : Cover (terminal n) s211 ys) :
    Cover (terminal (n+1)) s122 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,3,2]) l r (by decide)

theorem r815 {n xs ys} (l : Cover (terminal n) s18 xs) (r : Cover (terminal n) s56 ys) :
    Cover (terminal (n+1)) s133 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2]) l r (by decide)

theorem r816 {n xs ys} (l : Cover (terminal n) s72 xs) (r : Cover (terminal n) s64 ys) :
    Cover (terminal (n+1)) s133 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2]) l r (by decide)

theorem r817 {n xs ys} (l : Cover (terminal n) s69 xs) (r : Cover (terminal n) s11 ys) :
    Cover (terminal (n+1)) s84 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,2]) l r (by decide)

theorem r818 {n xs ys} (l : Cover (terminal n) s97 xs) (r : Cover (terminal n) s8 ys) :
    Cover (terminal (n+1)) s84 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,3,2,2]) l r (by decide)

theorem r819 {n xs ys} (l : Cover (terminal n) s34 xs) (r : Cover (terminal n) s3 ys) :
    Cover (terminal (n+1)) s84 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,2]) l r (by decide)

theorem r820 {n xs ys} (l : Cover (terminal n) s30 xs) (r : Cover (terminal n) s153 ys) :
    Cover (terminal (n+1)) s71 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,2,2]) l r (by decide)

theorem r821 {n xs ys} (l : Cover (terminal n) s85 xs) (r : Cover (terminal n) s194 ys) :
    Cover (terminal (n+1)) s71 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,2]) l r (by decide)

theorem r822 {n xs ys} (l : Cover (terminal n) s104 xs) (r : Cover (terminal n) s202 ys) :
    Cover (terminal (n+1)) s71 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,6,5,5]) l r (by decide)

theorem r823 {n xs ys} (l : Cover (terminal n) s80 xs) (r : Cover (terminal n) s14 ys) :
    Cover (terminal (n+1)) s49 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,2]) l r (by decide)

theorem r824 {n xs ys} (l : Cover (terminal n) s100 xs) (r : Cover (terminal n) s14 ys) :
    Cover (terminal (n+1)) s49 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,3,2,3,2]) l r (by decide)

theorem r825 {n xs ys} (l : Cover (terminal n) s58 xs) (r : Cover (terminal n) s34 ys) :
    Cover (terminal (n+1)) s51 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,6,5]) l r (by decide)

theorem r826 {n xs ys} (l : Cover (terminal n) s45 xs) (r : Cover (terminal n) s98 ys) :
    Cover (terminal (n+1)) s51 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[7,4,2,3,2]) l r (by decide)

theorem r827 {n xs ys} (l : Cover (terminal n) s59 xs) (r : Cover (terminal n) s35 ys) :
    Cover (terminal (n+1)) s51 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[4,5,6,5]) l r (by decide)

theorem r828 {n xs ys} (l : Cover (terminal n) s178 xs) (r : Cover (terminal n) s94 ys) :
    Cover (terminal (n+1)) s200 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2]) l r (by decide)

theorem r829 {n xs ys} (l : Cover (terminal n) s155 xs) (r : Cover (terminal n) s89 ys) :
    Cover (terminal (n+1)) s200 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[0,4,2]) l r (by decide)

theorem r830 {n xs ys} (l : Cover (terminal n) s132 xs) (r : Cover (terminal n) s87 ys) :
    Cover (terminal (n+1)) s80 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[6,5]) l r (by decide)

theorem r831 {n xs ys} (l : Cover (terminal n) s8 xs) (r : Cover (terminal n) s0 ys) :
    Cover (terminal (n+1)) s2 (xs.map (false::·)++ys.map (true::·)) :=
  route (ops:=[]) l r (by decide)

end QUniform.Tracks.Data
