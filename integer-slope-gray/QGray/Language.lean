import QGray.Basic
import Mathlib.Data.List.Nodup

namespace QGray.Language

abbrev zeros (a : ℕ) : Word := List.replicate a false
abbrev ones (b : ℕ) : Word := List.replicate b true

/-- A terminal zero-run, or a maximal positive zero-run followed by a positive
one-run satisfying the strict slope-two bound, then another such tail. -/
inductive Tail : Word → Prop
  | finish (a : ℕ) : Tail (zeros a)
  | block (a b : ℕ) {w : Word} (h : b+1 < 2*(a+1)) (next : Tail w) :
      Tail (zeros (a+1) ++ ones (b+1) ++ w)

/-- Initial ones are unrestricted. Every following maximal zero/one pair is a
`Tail.block`. A final run of zeros has no restriction. -/
def Original (w : Word) : Prop := ∃ b t, Tail t ∧ w = ones b ++ t

private def semantics : State → Word → Prop
  | .o c,w => ∃ b t, b ≤ c ∧ Tail t ∧ w = ones b ++ t
  | .z a,w => Tail (zeros a ++ w)

private theorem no_true_head {w : Word} : ¬Tail (true::w) := by
  intro h
  generalize he : true::w = u at h
  cases h with
  | finish a => cases a <;> simp [List.replicate_succ] at he
  | block a b h t => simp [List.replicate_succ] at he

private theorem align {a c : ℕ} {u v : Word}
    (h : zeros a ++ true::u = zeros c ++ true::v) : a=c ∧ u=v := by
  induction a generalizing c with
  | zero => cases c <;> simp_all [List.replicate_succ]
  | succ a ih =>
    cases c with
    | zero => simp [List.replicate_succ] at h
    | succ c =>
      have hc := ih (c:=c) (by simpa [List.replicate_succ] using h)
      exact ⟨by omega,hc.2⟩

private theorem no_run {a c : ℕ} {u : Word} :
    zeros a ++ true::u ≠ zeros c := by
  intro h
  have hh : true ∈ zeros a ++ true::u := by simp
  rw [h] at hh
  simp at hh

private theorem z_true {a : ℕ} (ha : 0<a) (w : Word) :
    semantics (.z a) (true::w) ↔ semantics (.o (2*a-2)) w := by
  change Tail (zeros a ++ true::w) ↔ _
  constructor
  · intro h
    generalize he : zeros a ++ true::w = u at h
    cases h with
    | finish c => exact (no_run he).elim
    | @block c b tail bound ht =>
      have h' : zeros a ++ true::w = zeros (c+1) ++ true::(ones b ++ tail) := by
        simpa only [List.append_assoc, List.replicate_succ, List.cons_append] using he
      obtain ⟨rfl,hw⟩ := align h'
      exact ⟨b,_,by omega,ht,hw⟩
  · rintro ⟨b,t,bound,ht,rfl⟩
    obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
    simpa only [List.append_assoc, List.replicate_succ, List.cons_append] using
      (Tail.block c b (by omega) ht)

private theorem z_false (a : ℕ) (w : Word) :
    semantics (.z a) (false::w) ↔ semantics (.z (a+1)) w := by
  simp only [semantics, List.replicate_succ', List.append_assoc,
    List.singleton_append]

private theorem o_false (c : ℕ) (w : Word) :
    semantics (.o c) (false::w) ↔ semantics (.z 1) w := by
  constructor
  · rintro ⟨b,t,hb,ht,he⟩
    cases b with
    | zero =>
      simp at he
      change Tail (false::w)
      rwa [he]
    | succ b => simp [List.replicate_succ] at he
  · intro h
    exact ⟨0,false::w,by omega,h,rfl⟩

private theorem o_true (c : ℕ) (w : Word) :
    semantics (.o c) (true::w) ↔ 1≤c ∧ semantics (.o (c-1)) w := by
  constructor
  · rintro ⟨b,t,hb,ht,he⟩
    cases b with
    | zero =>
      simp at he
      exact (no_true_head (he ▸ ht)).elim
    | succ b =>
      exact ⟨by omega,b,t,by omega,ht,by simpa [List.replicate_succ] using he⟩
  · rintro ⟨hc,b,t, hb, ht,rfl⟩
    exact ⟨b+1,t,by omega,ht,by simp [List.replicate_succ]⟩

private def Good : State → Prop | .o _ => True | .z a => 0<a

private theorem put_eq {d e : Digit} {u v : Word} :
    put d u = put e v ↔ d=e ∧ u=v := by
  cases d <;> cases e <;> simp [put]

private theorem digit_sem (s : State) (hs : Good s) (d : Digit) (w : Word) :
    semantics s (put d w) ↔ ∃ z, (d,z) ∈ children s ∧ semantics z w := by
  cases s with
  | o c =>
    have hc : 1 ≤ c-1 ↔ 2≤c := by omega
    cases d <;> by_cases h1 : 1 ≤ c <;> by_cases h2 : 2 ≤ c <;>
      simp [put,o_true,o_false,z_false,z_true,children,Nat.sub_sub,hc,h1,h2]
    all_goals omega
  | z a =>
    change 0 < a at hs
    have ha : 1 ≤ 2*a-2 ↔ 2≤a := by omega
    have hb : 2*(a+1)-2 = 2*a := by omega
    cases d <;> by_cases h2 : 2 ≤ a <;>
      simp [put,z_false,z_true,hs,o_true,o_false,children,ha,h2,hb,Nat.sub_sub]

private theorem child_good (s : State) {d : Digit} {z : State}
    (h : (d,z) ∈ children s) : Good z := by
  cases s <;> simp only [children] at h <;> split_ifs at h <;>
    simp at h <;> aesop (add simp Good)

private theorem empty_sem (s : State) : semantics s [] := by
  cases s with
  | o c => exact ⟨0,[],by omega,Tail.finish 0,rfl⟩
  | z a => simpa [semantics] using Tail.finish a

private theorem mem_pair {s : State} {k : ℕ} {d : Digit} {w : Word} :
    put d w ∈ family s (k+1) ↔ ∃ z, (d,z) ∈ children s ∧ w ∈ family z k := by
  simp [family, List.mem_flatMap, List.mem_map, put_eq]
  aesop

private theorem mem_raw (k : ℕ) (s : State) (hs : Good s) (w : Word) :
    w ∈ family s k ↔ w.length=2*k ∧ semantics s w := by
  induction k generalizing s w with
  | zero =>
    cases w <;> simp [family,empty_sem]
  | succ k ih =>
    have step (d : Digit) (u : Word) :
        put d u ∈ family s (k+1) ↔ (put d u).length=2*(k+1) ∧ semantics s (put d u) := by
      rw [mem_pair,digit_sem s hs]
      have len : (put d u).length= u.length+2 := by cases d <;> simp [put]
      rw [len]
      constructor
      · rintro ⟨z,hz,hw⟩
        obtain ⟨l,h⟩ := (ih z (child_good s hz) u).mp hw
        exact ⟨by omega,z,hz,h⟩
      · rintro ⟨l,z,hz,h⟩
        exact ⟨z,hz,(ih z (child_good s hz) u).mpr ⟨by omega,h⟩⟩
    cases w with
    | nil =>
      have positive : 0 ≠ 2*(k+1) := by omega
      simp [family,List.mem_flatMap,put,positive]
      rintro x y _ u _ h
      cases x <;> cases h
    | cons a u =>
      cases u with
      | nil =>
        have h : 1 ≠ 2*(k+1) := by omega
        simp [family,List.mem_flatMap,put,h]
        rintro x y _ u _ he
        cases x <;> cases he
      | cons b v =>
        cases a <;> cases b
        · exact step .d0 v
        · exact step .d1 v
        · exact step .d2 v
        · exact step .d3 v

private theorem unlimited (w : Word) (c : ℕ) (hw : w.length≤c) :
    semantics (.o c) w ↔ Original w := by
  constructor
  · rintro ⟨b,t,_,ht,he⟩
    exact ⟨b,t,ht,he⟩
  · rintro ⟨b,t,ht,rfl⟩
    simp at hw
    exact ⟨b,t,by omega,ht,rfl⟩

theorem family_mem (k : ℕ) (w : Word) :
    w ∈ family (.o (2*k)) k ↔ w.length=2*k ∧ Original w := by
  rw [mem_raw k (.o (2*k)) trivial]
  exact and_congr_right fun h => unlimited _ _ h.le

private theorem distinct_digits (s : State) :
    (children s).Pairwise (fun p q => p.1 ≠ q.1) := by
  cases s <;> simp only [children] <;> split_ifs <;> simp

theorem family_nodup (k : ℕ) (s : State) : (family s k).Nodup := by
  induction k generalizing s with
  | zero => simp [family]
  | succ k ih =>
    apply List.nodup_flatMap.mpr
    refine ⟨fun p _ => (ih p.2).map (fun x y h => (put_eq.mp h).2), ?_⟩
    apply (distinct_digits s).imp
    intro p q hp
    apply List.disjoint_iff_ne.mpr
    intro x hx y hy he
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact hp (put_eq.mp he).1

/-- For odd lengths the first bit is singled out before forming two-bit classes. -/
def wordsAt (n : ℕ) : List Word :=
  if n%2=0 then family (.o n) (n/2) else
    (family (.z 1) (n/2)).map (false::·) ++ (family (.o (n-1)) (n/2)).map (true::·)

@[simp] theorem wordsAt_even (k : ℕ) : wordsAt (2*k) = family (.o (2*k)) k := by
  simp [wordsAt]

@[simp] theorem wordsAt_odd (k : ℕ) : wordsAt (2*k+1) =
    (family (.z 1) k).map (false::·) ++ (family (.o (2*k)) k).map (true::·) := by
  have rem : (2*k+1)%2=1 := by omega
  have half : (2*k+1)/2=k := by omega
  simp [wordsAt,rem,half]

theorem wordsAt_nodup (n : ℕ) : (wordsAt n).Nodup := by
  obtain ⟨k,rfl | rfl⟩ : ∃ k, n=2*k ∨ n=2*k+1 := ⟨n/2,by omega⟩
  · simpa using family_nodup k (.o (2*k))
  · rw [wordsAt_odd, List.nodup_append]
    refine ⟨(family_nodup k _).map (fun _ _ h => (List.cons.inj h).2),
      (family_nodup k _).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    simp [List.disjoint_iff_ne]

theorem wordsAt_mem (n : ℕ) (w : Word) :
    w ∈ wordsAt n ↔ w.length=n ∧ Original w := by
  obtain ⟨k,rfl | rfl⟩ : ∃ k, n=2*k ∨ n=2*k+1 := ⟨n/2,by omega⟩
  · simpa using family_mem k w
  · rw [wordsAt_odd]
    cases w with
    | nil => simp
    | cons b w =>
      by_cases he : w.length=2*k
      · have l : (b::w).length ≤ 2*k+1 := by simp [he]
        rw [←unlimited _ (2*k+1) l]
        cases b <;> simp [List.mem_map,mem_raw k (.z 1) (by simp [Good]) w,mem_raw k (.o (2*k)) trivial w,o_true,o_false,he]
      · have l : (b::w).length ≠ 2*k+1 := by simp [he]
        cases b <;> simp [List.mem_map,mem_raw k (.z 1) (by simp [Good]) w,mem_raw k (.o (2*k)) trivial w,he,l]

/-- Count unequal coordinates. The public characterization includes equal lengths. -/
def hamming (w v : Word) : ℕ :=
  (w.zipWith (fun a b => if a=b then 0 else 1) v).sum

private theorem hamming_zero (w v : Word) (h : w.length=v.length) :
    hamming w v=0 ↔ w=v := by
  induction w generalizing v with
  | nil => cases v <;> simp_all [hamming]
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp at h
      by_cases hab : a=b
      · subst b
        simpa [hamming] using ih v h
      · simp [hamming,hab]

theorem adj_iff_hamming (w v : Word) :
    Adj w v ↔ w.length=v.length ∧ hamming w v=1 := by
  induction w generalizing v with
  | nil => cases v <;> simp [Adj,differs,hamming]
  | cons a u ih =>
    cases v with
    | nil => simp [Adj,differs,hamming]
    | cons b v =>
      by_cases hab : a=b
      · subst b
        simpa [Adj,differs,hamming] using ih v
      · simp only [Adj,differs,if_neg hab,decide_eq_true_eq,List.length_cons,Nat.succ.injEq]
        rw [show hamming (a::u) (b::v) = 1+hamming u v by simp [hamming,hab]]
        constructor
        · rintro rfl
          simpa using (hamming_zero u u rfl).mpr rfl
        · rintro ⟨l,h⟩
          exact (hamming_zero _ _ l).mp (by omega)

end QGray.Language
