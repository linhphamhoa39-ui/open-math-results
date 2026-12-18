import FibRun.Hamilton.ProfilePeriod
import FibRun.Hamilton.Coverage

namespace FibRun.Hamilton.CutBlocks

open LowProfile
abbrev E := ℤ × ℤ

theorem edges_append (xs ys : List ℤ) :
    originalEdges (xs++ys)=originalEdges xs++pair xs.getLast? ys.head?++originalEdges ys := by
  induction xs with
  | nil => simp [originalEdges,pair]
  | cons x xs ih =>
    cases xs with
    | nil => cases ys <;> rfl
    | cons y xs =>
      simpa only [List.cons_append,List.getLast?_cons_cons] using (congrArg ((x,y)::·) ih)

theorem keeps_append {es fs : List E} {xs ys : List ℤ}
    (hx : es.Sublist (originalEdges xs)) (hy : fs.Sublist (originalEdges ys)) :
    (es++fs).Sublist (originalEdges (xs++ys)) := by
  rw [edges_append,List.append_assoc]
  exact hx.append (hy.trans (List.sublist_append_right _ _))

theorem keeps_infix {es : List E} {xs ys : List ℤ} (h : es.Sublist (originalEdges xs)) (hi : xs <:+: ys) :
    es.Sublist (originalEdges ys) := by
  obtain ⟨l,r,rfl⟩ := hi
  simpa only [List.nil_append,List.append_nil] using
    keeps_append (keeps_append (List.nil_sublist (originalEdges l)) h) (List.nil_sublist (originalEdges r))

theorem edges_map (f : ℤ → ℤ) (xs : List ℤ) :
    originalEdges (xs.map f)=(originalEdges xs).map (Prod.map f f) := by
  cases xs with
  | nil => rfl
  | cons x xs => exact List.zip_map

def flipped (es : List E) := es.reverse.map Prod.swap

theorem edges_reverse (xs : List ℤ) : originalEdges xs.reverse=flipped (originalEdges xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y xs =>
      rw [List.reverse_cons,edges_append,ih]
      simp only [List.getLast?_reverse,List.head?_cons,originalEdges,List.tail_cons,List.zip_cons_cons,
        flipped,List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
      simp [pair,Prod.swap]

def words (e : OneGray.Expr) := e.literal Z []

theorem words_parts (es : List OneGray.Expr) : words (OneGray.parts es)=es.flatMap words := by
  suffices h : ∀ a,words (es.foldl OneGray.Expr.append a)=words a++es.flatMap words by
    simpa [OneGray.parts,show words OneGray.Expr.empty=[] from rfl] using h .empty
  induction es with
  | nil => simp
  | cons e es ih =>
    intro a; change words (es.foldl _ (.append a e))=_
    rw [ih,show words (.append a e)=words a++words e from rfl]
    simp only [List.flatMap_cons,List.append_assoc]

def group (m r : ℕ) := words (OneGray.delta m r)

def centerWords (m : ℕ) : List ℤ := if m%4=0 then [1,0] else [0]

theorem grouped (m : ℕ) (hm : 4≤m) :
    Z m=(ids m 5 1).flatMap (group m) ++ centerWords m ++ (ids m 3 3).reverse.flatMap (group m) := by
  rw [Z_eq (by omega)]
  change words (OneGray.zeroRule m)=_
  simp only [OneGray.zeroRule,Id.run,pure,bind,if_neg (by omega : ¬m≤2),if_neg (by omega : m≠3),
    words_parts,List.flatMap_append,List.flatMap_map,Function.comp_def]
  split <;> simp_all [ids,centerWords,List.flatMap_cons,List.flatMap_nil,group,words,
    OneGray.Expr.literal] <;> rfl

theorem finish_group {m : ℕ} (hm : 9≤m) :
    ∃ front, Z m=front++(Z (m-3)).map ((2:ℤ)^(m-3)+·) := by
  have hr := ids_shift (m-4) 3 3 (by decide) (by omega)
  rw [show m-4+4=m by omega] at hr
  rw [grouped m (by omega),hr,List.reverse_cons,List.flatMap_append]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [←List.append_assoc]
  have h : group m 3=(Z (m-3)).map ((2:ℤ)^(m-3)+·) := by
    simp [group,words,OneGray.delta,Id.run,OneGray.prefixedZ,OneGray.block,OneGray.Expr.literal]
  rw [h]
  exact ⟨_,rfl⟩

end FibRun.Hamilton.CutBlocks
