import QUniform.Basic
import Mathlib.Data.List.Nodup

namespace QUniform

abbrev zeros (a : ℕ) : Word := List.replicate a false
abbrev ones (b : ℕ) : Word := List.replicate b true

/-- A terminal zero-run, or a maximal positive zero-run followed by a positive
one-run satisfying the strict slope bound, then another such tail. -/
inductive Tail (q : ℕ) : Word → Prop
  | finish (a : ℕ) : Tail q (zeros a)
  | block (a b : ℕ) {w : Word} (h : b+1 < q*(a+1)) (next : Tail q w) :
      Tail q (zeros (a+1) ++ ones (b+1) ++ w)

/-- Initial ones are unrestricted. Every following maximal zero/one pair is a
`Tail.block`. A final run of zeros has no restriction. -/
def Original (q : ℕ) (w : Word) : Prop := ∃ b t, Tail q t ∧ w = ones b ++ t

private def semantics (q : ℕ) : State → Word → Prop
  | .o c,w => ∃ b t, b ≤ c ∧ Tail q t ∧ w = ones b ++ t
  | .z a,w => Tail q (zeros a ++ w)

private theorem no_true_head {q : ℕ} {w : Word} : ¬Tail q (true::w) := by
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

private theorem z_true {q a : ℕ} (ha : 0<a) (hqa : 2≤q*a) (w : Word) :
    semantics q (.z a) (true::w) ↔ semantics q (.o (q*a-2)) w := by
  change Tail q (zeros a ++ true::w) ↔ _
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
    have small (x b : ℕ) (hx : 2≤x) (hb : b≤x-2) : b+1<x := by omega
    simpa only [List.append_assoc, List.replicate_succ, List.cons_append] using
      (Tail.block (q:=q) c b (small _ _ hqa bound) ht)

private theorem z_blocked {q a : ℕ} (hn : ¬2≤q*a) (w : Word) :
    ¬semantics q (.z a) (true::w) := by
  intro h
  change Tail q (zeros a ++ true::w) at h
  generalize he : zeros a ++ true::w = v at h
  cases h with
  | finish c => exact no_run he
  | @block c b tail bound ht =>
    have eqn : zeros a ++ true::w = zeros (c+1) ++ true::(ones b ++ tail) := by
      simpa only [List.append_assoc,List.replicate_succ,List.cons_append] using he
    obtain ⟨rfl,_⟩ := align eqn
    exact hn (le_trans (by omega : 2≤b+1+1) bound)

private theorem z_false (q a : ℕ) (w : Word) :
    semantics q (.z a) (false::w) ↔ semantics q (.z (a+1)) w := by
  simp only [semantics, List.replicate_succ', List.append_assoc,
    List.singleton_append]

private theorem o_false (q c : ℕ) (w : Word) :
    semantics q (.o c) (false::w) ↔ semantics q (.z 1) w := by
  constructor
  · rintro ⟨b,t,hb,ht,he⟩
    cases b with
    | zero =>
      simp at he
      change Tail q (false::w)
      rwa [he]
    | succ b => simp [List.replicate_succ] at he
  · intro h
    exact ⟨0,false::w,by omega,h,rfl⟩

private theorem o_true (q c : ℕ) (w : Word) :
    semantics q (.o c) (true::w) ↔ 1≤c ∧ semantics q (.o (c-1)) w := by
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

private theorem empty_sem (q : ℕ) (s : State) : semantics q s [] := by
  cases s with
  | o c => exact ⟨0,[],by omega,Tail.finish (q:=q) 0,rfl⟩
  | z a => simpa [semantics] using Tail.finish (q:=q) a

private def Valid : State → Prop | .o _ => True | .z a => 0<a

private theorem sem_allowed (q : ℕ) (_hq : 1≤q) (s : State) (hs : Valid s) (w : Word) :
    Allowed q s w=true ↔ semantics q s w := by
  induction w generalizing s with
  | nil => simp [Allowed,empty_sem]
  | cons b w ih =>
    cases s with
    | o c =>
      cases b with
      | false => simpa only [Allowed,onZero,o_false] using ih (.z 1) (by simp [Valid])
      | true =>
        cases c with
        | zero => simp [Allowed,onOne,o_true]
        | succ c => simpa only [Allowed,onOne,o_true,Nat.succ_sub_one,show 1≤c+1 by omega,true_and]
                      using ih (.o c) trivial
    | z a =>
      change 0<a at hs
      cases b with
      | false => simpa only [Allowed,onZero,z_false] using ih (.z (a+1)) (by simp [Valid])
      | true =>
        by_cases hc : 2≤q*a
        · simpa only [Allowed,onOne,if_pos hc,z_true hs hc] using ih (.o (q*a-2)) trivial
        · simp [Allowed,onOne,hc,z_blocked hc w]

theorem original_iff_allowed (q : ℕ) (hq : 1≤q) (w : Word) :
    Original q w ↔ Allowed q (.o w.length) w=true := by
  rw [sem_allowed q hq (.o _) trivial]
  constructor
  · rintro ⟨b,t,ht,rfl⟩
    exact ⟨b,t,by simp,ht,rfl⟩
  · rintro ⟨b,t,_,ht,he⟩
    exact ⟨b,t,ht,he⟩

theorem unrestricted_mem (q : ℕ) (hq : 1≤q) (n : ℕ) (w : Word) :
    w∈Words q (.o n) n ↔ w.length=n ∧ Original q w := by
  rw [words_mem]
  exact and_congr_right fun he => by rw [original_iff_allowed q hq,he]

end QUniform
