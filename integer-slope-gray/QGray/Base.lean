import QGray.Capacity
import QGray.Claims

namespace QGray
open Digit

/-- Decode a displayed integer witness into a binary word, most significant
bit first, retaining all leading zeros. -/
def decode : ℕ → ℕ → Word
  | 0,_ => []
  | w+1,x => x.testBit w::decode w x

private theorem certified {s : State} {k : ℕ} {u v : Word} (ls : List Word)
    (h : ls.Perm (family s k)) (c : ls.Chain' Adj)
    (hh : ls.head?=some u) (hl : ls.getLast?=some v) : Route s k u v :=
  ⟨⟨ls,h,c,hh,hl⟩⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 700000 in
private theorem baseO1 : Route (.o 1) 3 (E 3) (F 3) := by
  apply certified (([21,20,16,17,19,18,2,0,1,3,7,5,4,6,14,12,
    13,9,8,10,42,40,41,33,32,34,35,39,38,36,37] : List ℕ).map (decode 6)) <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 700000 in
private theorem baseZ1 : Route (.z 1) 3 (E 3) (F 3) := by
  apply certified (([21,20,16,17,19,18,26,24,25,29,28,12,13,15,14,6,
    4,5,7,3,1,0,2,10,8,9,41,40,42,34,32,33,
    35,39,38,36,37] : List ℕ).map (decode 6)) <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 700000 in
private theorem baseO0 : Route (.o 0) 3 (E 3) (G 3) := by
  apply certified (([21,20,16,17,19,18,2,0,1,3,7,6,4,5,13,12,
    14,10,8,9] : List ℕ).map (decode 6)) <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 700000 in
private theorem baseZ2G : Route (.z 2) 3 (F 3) (G 3) := by
  apply certified (([37,36,38,39,35,33,32,34,42,40,41,57,56,58,50,51,
    49,48,52,53,21,20,16,17,19,18,26,24,25,29,28,30,
    31,15,13,12,14,6,4,5,7,3,1,0,2,10,8,9] : List ℕ).map (decode 6)) <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 700000 in
private theorem baseO3 : Route (.o 3) 3 (F 3) (G 3) := by
  apply certified (([37,36,38,39,35,33,32,34,42,40,41,57,56,58,50,51,
    49,48,52,53,21,20,16,17,19,18,2,0,1,3,7,6,
    4,5,13,12,14,10,8,9] : List ℕ).map (decode 6)) <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 700000 in
private theorem baseZ2DE : Route (.z 2) 3 (E 3) (D 3) := by
  apply certified (([21,20,16,17,19,18,26,24,25,29,28,30,31,15,13,12,
    14,10,8,9,1,0,2,3,7,5,4,6,38,36,37,39,
    35,33,32,34,42,40,41,57,56,58,50,51,49,48,52,53] : List ℕ).map (decode 6)) <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 700000 in
private theorem baseZ2DF : Route (.z 2) 3 (F 3) (D 3) := by
  apply certified (([37,36,38,39,35,33,32,34,42,40,41,9,8,10,2,0,
    1,3,7,5,4,6,14,12,13,15,31,30,28,29,21,20,
    16,17,19,18,26,24,25,57,56,58,50,51,49,48,52,53] : List ℕ).map (decode 6)) <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 700000 in
private theorem baseO2H : Route (.o 2) 3 (E 3) (H 3) := by
  apply certified (([21,20,16,17,19,18,50,51,49,48,52,53,37,36,38,39,
    35,33,32,34,42,40,41,9,8,10,2,0,1,3,7,5,
    4,6,14,12,13] : List ℕ).map (decode 6)) <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 700000 in
private theorem baseO5H : Route (.o 5) 3 (E 3) (H 3) := by
  apply certified (([21,20,16,17,19,18,50,51,49,48,52,53,61,60,62,58,
    56,57,41,40,42,34,32,33,35,39,37,36,38,6,4,5,
    7,3,2,0,1,9,8,10,14,12,13] : List ℕ).map (decode 6)) <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 700000 in
private theorem baseO2T : Route (.o 2) 3 (E 3) (T 3) := by
  apply certified (([21,20,16,17,19,18,2,0,1,3,7,5,4,6,14,12,
    13,9,8,10,42,40,41,33,32,34,35,39,38,36,37,53,
    52,48,49,51,50] : List ℕ).map (decode 6)) <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 700000 in
private theorem baseZ3T : Route (.z 3) 3 (F 3) (T 3) := by
  apply certified (([37,36,38,39,35,33,32,34,42,40,41,9,8,10,2,0,
    1,3,7,5,4,6,14,12,13,15,31,30,28,29,21,20,
    16,17,19,18,26,24,25,57,56,58,62,60,61,53,52,48,
    49,51,50] : List ℕ).map (decode 6)) <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 700000 in
private theorem baseO4E : Route (.o 4) 3 (E 3) (decode 6 48) := by
  apply certified (([21,20,16,17,19,18,2,0,1,3,7,5,4,6,14,12,
    13,9,8,10,42,40,41,33,32,34,35,39,38,36,37,53,
    52,60,61,57,56,58,50,51,49,48] : List ℕ).map (decode 6)) <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 700000 in
private theorem baseO4F : Route (.o 4) 3 (F 3) (decode 6 48) := by
  apply certified (([37,36,38,39,35,33,32,34,42,40,41,9,8,10,14,12,
    13,5,4,6,7,3,1,0,2,18,19,17,16,20,21,53,
    52,60,61,57,56,58,50,51,49,48] : List ℕ).map (decode 6)) <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 700000 in
private theorem baseO6E : Route (.o 6) 3 (E 3) (decode 6 48) := by
  apply certified (([21,20,16,17,19,18,2,0,1,3,7,5,4,6,14,12,
    13,9,8,10,42,40,41,33,32,34,35,39,38,36,37,53,
    52,60,61,63,62,58,56,57,49,51,50,48] : List ℕ).map (decode 6)) <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 700000 in
private theorem baseO6F : Route (.o 6) 3 (F 3) (decode 6 48) := by
  apply certified (([37,36,38,39,35,33,32,34,42,40,41,9,8,10,14,12,
    13,5,4,6,7,3,1,0,2,18,19,17,16,20,21,53,
    52,60,61,63,62,58,56,57,49,51,50,48] : List ℕ).map (decode 6)) <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 700000 in
private theorem baseZ4E : Route (.z 4) 3 (E 3) (decode 6 48) := by
  apply certified (([21,20,16,17,19,18,26,24,25,29,28,30,31,15,13,12,
    14,6,4,5,7,3,1,0,2,10,8,9,41,40,42,34,
    32,33,35,39,38,36,37,53,52,60,61,63,62,58,56,57,
    49,51,50,48] : List ℕ).map (decode 6)) <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 700000 in
private theorem baseZ4F : Route (.z 4) 3 (F 3) (decode 6 48) := by
  apply certified (([37,36,38,39,35,33,32,34,42,40,41,9,8,10,2,0,
    1,3,7,5,4,6,14,12,13,15,31,30,28,29,21,20,
    16,17,19,18,26,24,25,57,56,58,62,63,61,60,52,53,
    49,51,50,48] : List ℕ).map (decode 6)) <;> decide

theorem stage_three : Stage 3 := by
  let f : Fixed 3 := ⟨baseO1,baseZ1,baseO0,baseZ2G,baseO3,baseZ2DE,baseZ2DF,baseO2H,baseO5H,baseO2T,baseZ3T⟩
  have ofull (c : ℕ) (hc : 6≤c) :
      Route (.o c) 3 (E 3) (decode 6 48) ∧ Route (.o c) 3 (F 3) (decode 6 48) := by
    unfold Route
    rw [family_o_cap 3 c 6 hc (by decide)]
    exact ⟨baseO6E,baseO6F⟩
  have zfull (a : ℕ) (ha : 4≤a) :
      Route (.z a) 3 (E 3) (decode 6 48) ∧ Route (.z a) 3 (F 3) (decode 6 48) := by
    unfold Route
    rw [family_z_cap 3 a 4 (by omega) (by decide)]
    exact ⟨baseZ4E,baseZ4F⟩
  have ohalf (a : ℕ) (ha : 2≤a) :
      Route (.o (2*a)) 3 (E 3) (decode 6 48) ∧ Route (.o (2*a)) 3 (F 3) (decode 6 48) := by
    by_cases e : a=2
    · subst a; exact ⟨baseO4E,baseO4F⟩
    · exact ofull _ (by omega)
  refine ⟨f,?_,?_⟩
  · intro a ha
    exact ⟨_,(ohalf a ha).1,(ohalf a ha).2,(zfull (a+2) (by omega)).1,(zfull (a+2) (by omega)).2⟩
  · intro t ht
    by_cases e : t=1
    · subst t; exact ⟨H 3,f.o2h,f.o5h⟩
    · exact ⟨_,(ohalf t (by omega)).1,(ofull (2*t+3) (by omega)).1⟩

end QGray
