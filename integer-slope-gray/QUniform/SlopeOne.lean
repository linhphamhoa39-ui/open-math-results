import QUniform.Language
import QUniform.Splice
import FibRun.Hamilton.Gray

namespace QUniform.SlopeOne
open FibRun FibRun.RunCount FibRun.Hamilton

private theorem prefix_zeros (k : ℕ) {v : Word} (h : Tail 1 v) : Tail 1 (zeros k++v) := by
  cases h with
  | finish a => simpa only [List.replicate_add] using Tail.finish (q:=1) (k+a)
  | block a b hb ht =>
    simpa only [Nat.add_assoc,List.replicate_add,List.append_assoc] using
      Tail.block (q:=1) (k+a) b (by omega) ht

private theorem tail_append {u v : Word} (hu : Tail 1 u) (hv : Tail 1 v) : Tail 1 (u++v) := by
  induction hu with
  | finish a => exact prefix_zeros a hv
  | block a b hb _ ih => simpa only [List.append_assoc] using Tail.block a b hb ih

private theorem padded_append {u v : Word} (hu : Padded u) (hv : Padded v) : Padded (u++v) := by
  induction hu with
  | nil => exact hv
  | zero _ ih => exact Padded.zero ih
  | block k _ ih => simpa only [List.append_assoc] using Padded.block k ih

private theorem padded_zeros (k : ℕ) : Padded (zeros k) := by
  induction k with
  | zero => exact .nil
  | succ k ih => exact Padded.zero ih

private theorem tail_of_padded {w : Word} (h : Padded w) : Tail 1 w.reverse := by
  induction h with
  | nil => exact .finish 0
  | zero _ ih => simpa only [List.reverse_cons] using tail_append ih (.finish 1)
  | block k _ ih =>
    have h := Tail.block (q:=1) (k+1) k (by omega) (.finish 0)
    simpa [List.reverse_append,List.append_assoc] using tail_append ih h

private theorem padded_of_tail {w : Word} (h : Tail 1 w) : Padded w.reverse := by
  induction h with
  | finish a => simpa using padded_zeros a
  | block a b hb _ ih =>
    have hh : b+2+(a-b-1)=a+1 := by omega
    have single := Padded.block b (padded_zeros (a-b-1))
    rw [List.append_assoc,←List.replicate_add,hh] at single
    simpa only [List.reverse_append,List.reverse_replicate,List.append_assoc] using padded_append ih single

private theorem tail_true {w : Word} : ¬ Tail 1 (true::w) := by
  intro h; generalize he : true::w=t at h
  cases h with
  | finish a => cases a <;> simp [List.replicate_succ] at he
  | block a b _ _ => simp [List.replicate_succ] at he

private theorem original_true (w : Word) : Original 1 (true::w) ↔ Original 1 w := by
  constructor
  · rintro ⟨b,t,ht,h⟩; cases b with
    | zero => simp only [List.replicate_zero,List.nil_append] at h; exact False.elim (tail_true (h.symm ▸ ht))
    | succ b => exact ⟨b,t,ht,by simpa [List.replicate_succ] using h⟩
  · rintro ⟨b,t,ht,h⟩; exact ⟨b+1,t,ht,by simp [List.replicate_succ,h]⟩

private theorem original_false (w : Word) : Original 1 (false::w) ↔ Tail 1 (false::w) := by
  constructor
  · rintro ⟨b,t,ht,h⟩; cases b with
    | zero => simpa using h.symm ▸ ht
    | succ b => simp [List.replicate_succ] at h
  · exact fun h => ⟨0,_,h,rfl⟩

private def value (w : Word) : ℤ := little w.reverse

private noncomputable def decode (n : ℕ) (x : ℤ) : Word := by
  classical
  exact if h : Legal n x then (Classical.choose h).reverse else []

private theorem decoded {n : ℕ} {x : ℤ} (h : Legal n x) :
    (decode n x).length=n ∧ Tail 1 (decode n x) ∧ value (decode n x)=x := by
  have spec := Classical.choose_spec h
  simp only [decode,dif_pos h,List.length_reverse,value,List.reverse_reverse]
  exact ⟨spec.2.1,tail_of_padded spec.1,spec.2.2⟩

private theorem value_inj {u v : Word} (hl : u.length=v.length) (he : value u=value v) : u=v := by
  apply List.reverse_inj.mp
  apply little_injective (by simpa using hl)
  unfold value at he; exact_mod_cast he

private theorem value_legal {w : Word} {n : ℕ} (ht : Tail 1 w) (hn : w.length=n) : Legal n (value w) :=
  ⟨w.reverse,padded_of_tail ht,by simpa using hn,rfl⟩

private theorem decode_encode {w : Word} {n : ℕ} (ht : Tail 1 w) (hn : w.length=n) :
    decode n (value w)=w := by
  have hd := decoded (value_legal ht hn)
  exact value_inj (hd.1.trans hn.symm) hd.2.2

private theorem edge_prefix (w : Word) {u v : Word} (h : Edge u v) : Edge (w++u) (w++v) := by
  induction w with
  | nil => exact h
  | cons b w ih => exact edge_cons _ ih

private theorem reverse_edge {u v : Word} (h : AdjIn u v) : Edge u.reverse v.reverse := by
  induction h with
  | head b w =>
    simp only [List.reverse_cons]; apply edge_prefix
    cases b <;> decide
  | tail b _ ih => simpa only [List.reverse_cons] using edge_pad ih [b]

private noncomputable def zerosPath (n : ℕ) := (Z n).map (decode n)

private theorem zeros_mem (n : ℕ) (w : Word) : w∈zerosPath n ↔ w.length=n ∧ Tail 1 w := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    have hd := decoded (mem_Z.mp hx); exact ⟨hd.1,hd.2.1⟩
  · rintro ⟨hl,ht⟩
    exact List.mem_map.mpr ⟨value w,mem_Z.mpr (value_legal ht hl),decode_encode ht hl⟩

private theorem zeros_nodup (n : ℕ) : (zerosPath n).Nodup := by
  apply (nodup_Z n).map_on
  intro x hx y hy he
  exact (decoded (mem_Z.mp hx)).2.2.symm.trans ((congrArg value he).trans (decoded (mem_Z.mp hy)).2.2)

private theorem zeros_edges (n : ℕ) : (zerosPath n).Chain' Edge := by
  apply (List.chain'_map _).mpr
  apply (List.Chain'.iff_mem.mp (bkv_path n).2.2).imp
  rintro x y ⟨hx,hy,he⟩
  have dx := decoded (mem_Z.mp hx); have dy := decoded (mem_Z.mp hy)
  rw [←dx.2.2,←dy.2.2] at he
  have h := (bitEdge_iff_adjIn (u:=(decode n x).reverse) (v:=(decode n y).reverse) (by simp [dx.1,dy.1])).mp he
  simpa using reverse_edge h

private theorem final_legal (n : ℕ) : Legal n (V n) :=
  mem_Z.mp (List.mem_of_getLast? (gray_Z n).last)

private theorem endpoint_shift (n : ℕ) : decode (n+1) (V n)=false::decode n (V n) := by
  have hd := decoded (final_legal n)
  have ht : Tail 1 (false::decode n (V n)) := prefix_zeros 1 hd.2.1
  have hv : value (false::decode n (V n))=V n := by
    simpa [value,List.reverse_cons,little] using hd.2.2
  exact (congrArg (decode (n+1)) hv.symm).trans
    (decode_encode (n:=n+1) ht (by simp [hd.1]))

private noncomputable def order : ℕ → List Word
  | 0 => [[]]
  | n+1 => ((order n).map (true::·)) ++ zerosPath (n+1)

private theorem order_last (n : ℕ) : (order n).getLast?=some (decode n (V n)) := by
  cases n with
  | zero =>
    have h := (decoded (final_legal 0)).1
    simp [order,List.length_eq_zero_iff.mp h]
  | succ n =>
    simp [order,List.getLast?_append,zerosPath,(gray_Z (n+1)).last]

private theorem order_mem (n : ℕ) (w : Word) : w∈order n ↔ w.length=n ∧ Original 1 w := by
  induction n generalizing w with
  | zero =>
    have h : Original 1 [] := ⟨0,[],.finish 0,rfl⟩
    cases w <;> simp [order,h]
  | succ n ih =>
    cases w with
    | nil => simp [order,zeros_mem]
    | cons b w =>
      cases b with
      | false => simp [order,zeros_mem,original_false]
      | true => simp [order,zeros_mem,original_true,tail_true,ih]

private theorem order_nodup (n : ℕ) : (order n).Nodup := by
  induction n with
  | zero => simp [order]
  | succ n ih =>
    apply List.nodup_append.mpr
    refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),zeros_nodup _,?_⟩
    apply List.disjoint_iff_ne.mpr
    intro a ha b hb h
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    exact tail_true (h.symm ▸ ((zeros_mem _ _).mp hb).2)

private theorem order_edges (n : ℕ) : (order n).Chain' Edge := by
  induction n with
  | zero => simp [order]
  | succ n ih =>
    apply ((List.chain'_map _).mpr (ih.imp (fun _ _ h => edge_cons true h))).append (zeros_edges _) ?_
    rw [List.getLast?_map,order_last]
    simp only [zerosPath,List.head?_map,(gray_Z (n+1)).head,Nat.add_sub_cancel,Option.map_some,
      Option.mem_def,Option.some.injEq]
    intro a ha b hb
    simp at ha hb
    subst a; subst b
    rw [endpoint_shift]; simp [Edge,oneBit]

/-- All slope-one words are obtained by joining the zero-initial BKV order after
   the words beginning with a free one. The shared suffix is the published endpoint. -/
theorem full (n : ℕ) : GrayPath (Words 1 (.o n) n) := by
  exact ⟨order n,(List.perm_ext_iff_of_nodup (order_nodup n) (words_nodup _ _ _)).mpr
    (fun w => (order_mem n w).trans (unrestricted_mem 1 (by decide) n w).symm),order_edges n⟩

end QUniform.SlopeOne
