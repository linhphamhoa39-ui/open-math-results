import QUniform.Tracks.Data.Numbers

namespace QUniform.Tracks
open Data

def typeAt (q : ℕ) (s : Form) : ℕ := (if q=3 then profile3 else profile4) (key q s)

def number (q : ℕ) (s : Form) := min 371 ((if q=3 then clause3 else clause4) s)

def expected (q : ℕ) (s : Form) :=
  (typeAt q s,typeAt q (left q s),((right q s).map (typeAt q)).getD 0)

def test (q : ℕ) (s : Form) : Bool :=
  decide (descriptor (number q s)=expected q s)

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem finiteO3 : ∀ c h : Fin 25, c.val+h.val=0 ∨ test 3 (.o c h)=true := by decide
private theorem finiteZ3 : ∀ a d : Fin 25, a.val=0 ∨ test 3 (.z a d)=true := by decide
private theorem finiteF3 : ∀ n : Fin 25, n.val=0 ∨ test 3 (.f n)=true := by decide

private theorem finiteO4 : ∀ c h : Fin 36, c.val+h.val=0 ∨ test 4 (.o c h)=true := by decide
private theorem finiteZ4 : ∀ a d : Fin 36, a.val=0 ∨ test 4 (.z a d)=true := by decide
private theorem finiteF4 : ∀ n : Fin 36, n.val=0 ∨ test 4 (.f n)=true := by decide

theorem bounded_test (q : ℕ) (hq : q=3 ∨ q=4) (s : Form)
    (hs : Good s) (hp : 0<width q s) (hb : inBox q s) : test q s=true := by
  rcases hq with rfl|rfl
  · cases s with
    | o c h =>
      change c≤24 ∧ h≤24 at hb
      exact (finiteO3 ⟨c,by omega⟩ ⟨h,by omega⟩).resolve_left (Nat.ne_of_gt hp)
    | z a d =>
      change a≤24 ∧ d≤24 at hb
      exact (finiteZ3 ⟨a,by omega⟩ ⟨d,by omega⟩).resolve_left (Nat.ne_of_gt hs)
    | f n =>
      change n≤24 at hb
      exact (finiteF3 ⟨n,by omega⟩).resolve_left (Nat.ne_of_gt hp)
  · cases s with
    | o c h =>
      change c≤35 ∧ h≤35 at hb
      exact (finiteO4 ⟨c,by omega⟩ ⟨h,by omega⟩).resolve_left (Nat.ne_of_gt hp)
    | z a d =>
      change a≤35 ∧ d≤35 at hb
      exact (finiteZ4 ⟨a,by omega⟩ ⟨d,by omega⟩).resolve_left (Nat.ne_of_gt hs)
    | f n =>
      change n≤35 at hb
      exact (finiteF4 ⟨n,by omega⟩).resolve_left (Nat.ne_of_gt hp)

private theorem root3 : ∀ n : Fin 20, profile3 (.o n 0)∈rootNumbers := by decide
private theorem root4 : ∀ n : Fin 30, profile4 (.o n 0)∈rootNumbers := by decide

theorem root_mem (q : ℕ) (hq : q=3 ∨ q=4) (n : ℕ) : typeAt q (.o n 0)∈rootNumbers := by
  rcases hq with rfl|rfl
  · change profile3 (.o (rank 10 10 n) 0)∈rootNumbers
    apply root3 ⟨rank 10 10 n,?_⟩
    unfold rank; split <;> omega
  · change profile4 (.o (rank 24 6 n) 0)∈rootNumbers
    apply root4 ⟨rank 24 6 n,?_⟩
    unfold rank; split <;> omega

end QUniform.Tracks
