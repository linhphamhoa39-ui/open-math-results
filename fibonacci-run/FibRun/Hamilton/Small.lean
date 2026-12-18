import FibRun.Hamilton.Basic
import FibRun.Hamilton.BitRelation

namespace FibRun.Hamilton.Small

/-- An oriented spanning cycle in dimension 4, listed by its integer word encodings. -/
def path4 : List ℤ :=
  [4,6,2,3,1,9,8,0]

/-- An oriented spanning cycle in dimension 7, listed by its integer word encodings. -/
def path7 : List ℤ :=
  [12,28,24,25,9,73,72,64,65,67,66,70,68,4,36,
   32,33,35,34,50,48,49,17,16,18,2,6,14,15,7,
   3,1,0,8]

/-- An oriented spanning cycle in dimension 10, listed by its integer word encodings. -/
def path10 : List ℤ :=
  [292,288,289,291,290,258,259,263,262,270,268,260,256,257,265,
   264,280,281,273,272,274,402,400,401,385,387,391,390,386,384,
   388,396,392,393,137,136,140,132,128,130,134,135,131,129,145,
   144,146,18,16,17,49,48,50,114,112,113,121,120,56,57,
   25,24,8,9,1,65,67,66,70,68,100,96,97,99,35,
   33,32,0,4,12,28,60,62,30,31,15,14,6,7,3,
   2,34,98,226,227,225,224,228,196,198,194,195,193,192,200,
   201,73,72,64,576,584,585,577,579,578,582,580,516,524,540,
   536,537,521,520,512,513,515,519,527,526,518,514,530,528,529,
   561,560,562,546,547,545,544,548,36]

private def checked (u v : ℤ) := ∃ k : Fin 10, u.toNat ^^^ v.toNat=2^k.val

private instance : DecidableRel checked := fun u v => by unfold checked; infer_instance

private theorem checked_edge {u v : ℤ} (h : checked u v) : BitEdge u v := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,h⟩

/-- Appending the first word checks the closing edge with the same predicate
as every internal edge. -/
def certificate (n : ℕ) (xs : List ℤ) : Prop :=
  xs.Perm (Z (n+2)) ∧ (xs++xs.take 1).Chain' BitEdge ∧ 3≤xs.length

private theorem certify {n : ℕ} {xs : List ℤ} (h : xs.Perm (Z (n+2)))
    (hc : (xs++xs.take 1).Chain' checked) (hl : 3≤xs.length) : certificate n xs :=
  ⟨h,hc.imp (fun _ _ h=>checked_edge h),hl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2400000 in
theorem path4_checked : certificate 4 path4 := by apply certify <;> decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2400000 in
theorem path7_checked : certificate 7 path7 := by apply certify <;> decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2400000 in
theorem path10_checked : certificate 10 path10 := by apply certify <;> decide

theorem exists_small (n : ℕ) (hn : n=4 ∨ n=7 ∨ n=10) : ∃ xs, certificate n xs := by
  rcases hn with rfl|rfl|rfl
  · exact ⟨path4,path4_checked⟩
  · exact ⟨path7,path7_checked⟩
  · exact ⟨path10,path10_checked⟩

end FibRun.Hamilton.Small
