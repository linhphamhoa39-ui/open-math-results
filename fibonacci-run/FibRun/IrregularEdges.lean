import FibRun.IrregularDegree
import FibRun.CubeWords

namespace FibRun.IrregularDegree

open RunCount Cube

abbrev RunCode := ℕ × List (ℕ × ℕ)

def codeWord (c : RunCode) := label c.1 c.2

/-- Shorten the first run by deleting its left or right endpoint.
A singleton has just one deletion and its zeros merge into the preceding gap. -/
def firstMoves (p k e : ℕ) (rs : List (ℕ × ℕ)) : List RunCode :=
  match k with
  | 0 => [(p+e+3,rs)]
  | j+1 => [(p+1,(j,e+1)::rs),(p,(j,e+2)::rs)]

/-- All downward edge targets, in the order of the changed coordinate. -/
def moves (p : ℕ) : List (ℕ × ℕ) → List RunCode
  | [] => []
  | (k,e)::rs => firstMoves p k e rs ++ (moves e rs).map (fun c => (p,(k,c.1)::c.2))

private def good (s : State) (w : List Bool) := (downWords w).filter (accepts s)

private theorem keep_false {s t : State} (h : step s false = some t) (w : List Bool) :
    good s (false::w) = (good t w).map (false::·) := by
  simp [good, downWords, List.filter_map, Function.comp_def, accepts, h]

private theorem keep_true {s t : State} (h : step s true = some t) (w : List Bool) :
    good s (true::w) = (if accepts s (false::w) then [false::w] else []) ++
      (good t w).map (true::·) := by
  cases hf : accepts s (false::w) <;> simp only [accepts] at hf <;> simp [good, downWords, List.filter_map,
    Function.comp_def, List.filter_cons, hf, accepts, h]

private theorem prepend_zeros (p : ℕ) (w : List Bool) :
    good .free (zeroBits p ++ w) = (good .free w).map (zeroBits p ++ ·) := by
  induction p with
  | zero => simp [zeroBits]
  | succ p ih =>
    rw [show zeroBits (p+1) = false::zeroBits p from rfl,List.cons_append,keep_false (s:=.free) rfl,ih]
    simp [List.map_map,Function.comp_def]

private theorem mandatory_zeros (a : ℕ) (w : List Bool) :
    good (.zeros a) (zeroBits (a+1) ++ w) = (good .free w).map (zeroBits (a+1) ++ ·) := by
  induction a with
  | zero => exact keep_false rfl w
  | succ a ih =>
    rw [show zeroBits (a+1+1) = false::zeroBits (a+1) from rfl,List.cons_append,
      keep_false (s:=.zeros (a+1)) (t:=.zeros a) rfl,ih]
    simp [List.map_map,Function.comp_def]

private theorem read_short (k : ℕ) (w : List Bool) :
    accepts .free (oneBits k ++ (zeroBits (k+2) ++ w)) = accepts .free w := by
  cases k with
  | zero => exact read_free_zeros 2 w
  | succ k =>
    change accepts (.ones 0) (oneBits k ++ (zeroBits (k+1+2) ++ w)) = _
    rw [read_ones,Nat.zero_add]
    change accepts (.zeros k) (zeroBits (k+2) ++ w) = _
    rw [show zeroBits (k+2) = zeroBits (k+1) ++ zeroBits 1 from List.replicate_add (k+1) 1 false, List.append_assoc,
      read_zeros,read_free_zeros]

private theorem read_label' (p : ℕ) (rs : List (ℕ × ℕ)) : accepts .free (label p rs) = true := by
  rw [label,read_free_zeros,read_body]

/-- After a one has been kept, only the final one of the remaining run can be removed. -/
private theorem inner (a r : ℕ) (w : List Bool) (hw : accepts .free w = true) :
    good (.ones a) (oneBits r ++ (zeroBits (a+r+2) ++ w)) =
      (if r=0 then [] else [oneBits (r-1) ++ (false :: (zeroBits (a+r+2) ++ w))]) ++
      (good .free w).map (fun v => oneBits r ++ (zeroBits (a+r+2) ++ v)) := by
  induction r generalizing a with
  | zero =>
    change good (.ones a) (false :: (zeroBits (a+1) ++ w)) = _
    rw [keep_false (s:=.ones a) (t:=.zeros a) rfl, mandatory_zeros]
    simp [oneBits,zeroBits,List.replicate_succ,List.map_map,Function.comp_def]
  | succ r ih =>
    change good (.ones a) (true :: (oneBits r ++ (zeroBits (a+(r+1)+2) ++ w))) = _
    rw [keep_true (s:=.ones a) (t:=.ones (a+1)) rfl,
      show a+(r+1)+2=a+1+r+2 by omega,ih]
    cases r with
    | zero =>
      have h : accepts (.ones a) (false :: (oneBits 0 ++ (zeroBits (a+1+0+2) ++ w))) = true := by
        change accepts (.zeros a) (zeroBits (a+1+2) ++ w) = true
        rw [show zeroBits (a+1+2) = zeroBits (a+1) ++ zeroBits 2 from List.replicate_add _ _ _,
          List.append_assoc,read_zeros,read_free_zeros,hw]
      rw [h]
      simp [oneBits,List.map_map,Function.comp_def]
    | succ r =>
      have h : accepts (.ones a) (false :: (oneBits (r+1) ++ (zeroBits (a+1+(r+1)+2) ++ w))) = false := by
        cases a <;> rfl
      rw [h]
      simp [oneBits,List.replicate_succ,List.map_map,Function.comp_def]

private def localWords (k : ℕ) (w : List Bool) :=
  (false :: (oneBits k ++ (zeroBits (k+2) ++ w))) ::
    (if k=0 then [] else [oneBits k ++ (false :: (zeroBits (k+2) ++ w))])

private theorem block_good (k : ℕ) (w : List Bool) (hw : accepts .free w = true) :
    good .free (oneBits (k+1) ++ (zeroBits (k+2) ++ w)) =
      localWords k w ++ (good .free w).map (fun v => oneBits (k+1) ++ (zeroBits (k+2) ++ v)) := by
  change good .free (true :: (oneBits k ++ (zeroBits (k+2) ++ w))) = _
  rw [keep_true (s:=.free) (t:=.ones 0) rfl]
  have h : accepts .free (false :: (oneBits k ++ (zeroBits (k+2) ++ w))) = true := (read_short k w).trans hw
  have hg := inner 0 k w hw
  simp only [Nat.zero_add] at hg
  rw [h,hg]
  cases k <;> simp [localWords,oneBits,List.replicate_succ,List.map_map,Function.comp_def]

private theorem split_label (p k e : ℕ) (rs : List (ℕ × ℕ)) :
    label p ((k,e)::rs) = zeroBits p ++ (oneBits (k+1) ++ (zeroBits (k+2) ++ label e rs)) := by
  simp only [label,body,List.append_assoc,List.replicate_add (k+2) e]

private theorem first_words (p k e : ℕ) (rs : List (ℕ × ℕ)) :
    (firstMoves p k e rs).map codeWord = (localWords k (label e rs)).map (zeroBits p ++ ·) := by
  cases k with
  | zero =>
    apply congrArg (fun v : List Bool => [v])
    change zeroBits (p+e+3) ++ body rs = zeroBits p ++ (false :: (zeroBits 2 ++ (zeroBits e ++ body rs)))
    rw [show p+e+3=p+(3+e) by omega,show zeroBits (p+(3+e))=zeroBits p ++ zeroBits (3+e) from List.replicate_add _ _ _,
      show zeroBits (3+e)=zeroBits 3 ++ zeroBits e from List.replicate_add _ _ _,List.append_assoc,List.append_assoc]
    rfl
  | succ k =>
    simp only [firstMoves,codeWord,localWords,label,body,List.map_cons,List.map_nil,
      Nat.succ_ne_zero,if_false,List.cons.injEq,and_true,List.append_assoc]
    constructor
    · change zeroBits (p+1) ++ (oneBits (k+1) ++ (zeroBits (k+2+(e+1)) ++ body rs)) = _
      rw [show zeroBits (p+1) = zeroBits p ++ [false] from List.replicate_add p 1 false,
        show k+2+(e+1)=(k+1+2)+e by omega,
        show zeroBits (k+1+2+e)=zeroBits (k+1+2) ++ zeroBits e from List.replicate_add _ _ _,List.append_assoc,
        List.append_assoc]
      rfl
    · change zeroBits p ++ (oneBits (k+1) ++ (zeroBits (k+2+(e+2)) ++ body rs)) = _
      rw [show k+2+(e+2)=(k+1+2+e)+1 by omega]
      change zeroBits p ++ (oneBits (k+1) ++ (false :: (zeroBits (k+1+2+e) ++ body rs))) = _
      rw [show zeroBits (k+1+2+e) = zeroBits (k+1+2) ++ zeroBits e from List.replicate_add _ _ _,List.append_assoc]

/-- Accepted single downward flips of the padded label, in coordinate order. -/
theorem downWords_eq_moves (p : ℕ) (rs : List (ℕ × ℕ)) :
    (downWords (label p rs)).filter (accepts .free) = (moves p rs).map codeWord := by
  change good .free (label p rs) = _
  induction rs generalizing p with
  | nil =>
    rw [label,body,prepend_zeros]
    rfl
  | cons pair rs ih =>
    obtain ⟨k,e⟩ := pair
    rw [split_label,prepend_zeros,block_good _ _ (read_label' e rs),ih,
      moves]
    simp only [List.map_append]
    rw [first_words]
    simp [List.map_append,List.map_map,Function.comp_def,codeWord,split_label]

theorem downWords_nodup (w : List Bool) : (downWords w).Nodup := by
  induction w with
  | nil => simp [downWords]
  | cons b w ih =>
    have inject (b : Bool) : Function.Injective (b::· : List Bool → List Bool) :=
      fun _ _ h => (List.cons.inj h).2
    cases b with
    | false => exact ih.map (inject false)
    | true => simp [downWords,ih.map (inject true)]

theorem move_words_nodup (p : ℕ) (rs : List (ℕ × ℕ)) : ((moves p rs).map codeWord).Nodup := by
  rw [← downWords_eq_moves]
  exact (downWords_nodup _).filter _

theorem moves_nodup (p : ℕ) (rs : List (ℕ × ℕ)) : (moves p rs).Nodup :=
  List.Nodup.of_map codeWord (move_words_nodup p rs)

private theorem downWords_pad (w : List Bool) :
    downWords (w++[false,false]) = (downWords w).map (· ++ [false,false]) := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [downWords,ih,List.map_map,Function.comp_def]

/-- The same equality in the visible graph, with the mandatory zeros restored on each target. -/
theorem visible_downWords_eq_moves {w : List Bool} {p : ℕ} {rs : List (ℕ × ℕ)}
    (h : w++[false,false] = label p rs) :
    ((downWords w).filter valid).map (· ++ [false,false]) = (moves p rs).map codeWord := by
  rw [← downWords_eq_moves,← h,downWords_pad,List.filter_map]
  rfl

theorem mem_downWords {x y : List Bool} :
    y ∈ downWords x ↔ AdjIn x y ∧ y.count true < x.count true := by
  constructor
  · induction x generalizing y with
    | nil => simp [downWords]
    | cons b x ih =>
      intro hm
      cases b with
      | false =>
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
        obtain ⟨a,l⟩ := ih hv
        exact ⟨.tail false a,by simpa using l⟩
      | true =>
        rcases List.mem_cons.mp hm with rfl|ht
        · exact ⟨.head true _,by simp⟩
        · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
          obtain ⟨a,l⟩ := ih hv
          exact ⟨.tail true a,by simpa using l⟩
  · rintro ⟨adj,lt⟩
    induction adj with
    | head b w => cases b <;> simp_all [downWords]
    | tail b h ih =>
      cases b with
      | false => exact List.mem_map.mpr ⟨_,ih (by simpa using lt),rfl⟩
      | true => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,ih (by simpa using lt),rfl⟩)

/-- An oriented edge of the literal graph occurs in exactly one canonical move list entry. -/
theorem mem_move_words_iff {w v : List Bool} {p : ℕ} {rs : List (ℕ × ℕ)}
    (h : w++[false,false] = label p rs) :
    v++[false,false] ∈ (moves p rs).map codeWord ↔
    v ∈ literalNeighbors w.length w ∧ v.count true < w.count true := by
  rw [← visible_downWords_eq_moves h,literalNeighbors_eq w rfl,mem_neighbors]
  simp only [List.mem_map,List.mem_filter,mem_downWords,valid,accepts_iff_padded]
  constructor
  · rintro ⟨u,⟨⟨adj,lt⟩,padded⟩,hu⟩
    have uv := List.append_cancel_right hu
    subst v
    exact ⟨⟨adj,padded⟩,lt⟩
  · rintro ⟨⟨adj,padded⟩,lt⟩
    exact ⟨v,⟨⟨adj,lt⟩,padded⟩,rfl⟩

end FibRun.IrregularDegree
