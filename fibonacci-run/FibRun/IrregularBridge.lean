import Mathlib.SetTheory.Cardinal.Finite
import FibRun.IrregularGraph
import FibRun.IrregularMarkMoves

namespace FibRun.IrregularSeries
open RunCount IrregularDegree

private theorem body_length (rs : List Run) : (body rs).length = blocks rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨k,e⟩ := r
    simp [body,blocks,ih]
    omega

private theorem blocks_append (xs ys : List Run) : blocks (xs++ys) = blocks xs + blocks ys := by
  induction xs with
  | nil => simp [blocks]
  | cons r xs ih => obtain ⟨k,e⟩ := r; simp [blocks,ih,Nat.add_assoc]

private theorem whole_length (l : Left) (p : ℕ) (rs : List Run) :
    (codeWord (l.whole p rs)).length = flank l + p + blocks rs := by
  cases l with
  | initial => simp [Left.whole,codeWord,label,flank,body_length]
  | later s xs k =>
    simp [Left.whole,codeWord,label,flank,body_length,blocks_append,blocks]
    omega

theorem Mark.lengths (m : Mark) : (codeWord m.source).length = m.dimension+2 ∧
    (codeWord m.target).length = m.dimension+2 := by
  obtain ⟨l,p,e,t,rs⟩ := m
  cases t <;> simp [Mark.source,Mark.target,Mark.dimension,Tag.runIndex,Tag.core,whole_length,blocks] <;> omega

private def Mark.high (m : Mark) := visible (codeWord m.source)
private def Mark.low (m : Mark) := visible (codeWord m.target)

private theorem Mark.pads (m : Mark) :
    m.high ++ [false,false] = codeWord m.source ∧ m.low ++ [false,false] = codeWord m.target :=
  ⟨pad_visible (valid_label _ _) (by rw [m.lengths.1]; omega),
   pad_visible (valid_label _ _) (by rw [m.lengths.2]; omega)⟩

private theorem Mark.sizes (m : Mark) : m.high.length=m.dimension ∧ m.low.length=m.dimension := by
  obtain ⟨hh,hl⟩ := m.pads
  have he := congrArg List.length hh
  have hf := congrArg List.length hl
  simp only [List.length_append, List.length_cons, List.length_nil, m.lengths] at he hf
  omega

private theorem Mark.scoreDelta (m : Mark) :
    score m.target.1 m.target.2 = score m.source.1 m.source.2 + m.imbalance := by
  obtain ⟨l,p,e,t,r⟩ := m
  cases t with
  | single => exact single_score l p e r
  | first k => exact first_score l p e k r
  | last k => exact last_score l p e k r

private theorem orientedAt (m : Mark) :
    m.high ∈ hosts m.dimension ∧ m.low ∈ literalNeighbors m.dimension m.high ∧
    m.low.count true < m.high.count true ∧ imbalance m.dimension m.high m.low=m.imbalance := by
  obtain ⟨hh,hl⟩ := m.pads
  obtain ⟨sh,sl⟩ := m.sizes
  have hh' : m.high ∈ hosts m.dimension := host_iff.mpr ⟨sh,hh ▸ valid_label _ _⟩
  have hm := List.mem_map.mpr ⟨m.target, target_mem m, hl.symm⟩
  obtain ⟨adj,wt⟩ := (mem_move_words_iff hh).mp hm
  refine ⟨hh',sh ▸ adj,wt,?_⟩
  have dh : graphDegree m.dimension m.high = score m.source.1 m.source.2 := by
    unfold graphDegree; rw [←sh]; exact literal_degree_eq_score hh
  have dl : graphDegree m.dimension m.low = score m.target.1 m.target.2 := by
    unfold graphDegree; rw [←sl]; exact literal_degree_eq_score hl
  change imbalance _ m.high m.low = _
  rw [imbalance,dh,dl,m.scoreDelta]
  omega

/-- An unordered graph edge of imbalance d is equivalent to one marked deletion of weight (n,d). -/
noncomputable def edgeMarkEquiv (n d : ℕ) :
    {m : Mark // m.dimension=n ∧ m.imbalance=d} ≃ Edge n d := by
  let φ (m : {a : Mark // a.dimension=n ∧ a.imbalance=d}) : Oriented n d :=
    ⟨(m.val.high,m.val.low),by
      obtain ⟨a,ha,hd⟩ := m
      subst n; subst d
      exact (orientedAt a)⟩
  refine (Equiv.ofBijective φ ⟨?_,?_⟩).trans (edgeOrientation n d)
  · rintro ⟨a,ha⟩ ⟨b,hb⟩ h
    have hv : (a.high,a.low)=(b.high,b.low) := congrArg Subtype.val h
    have coded {s t : RunCode} (hs : codeWord s = codeWord t) : s=t :=
      Prod.ext (label_injective hs).1 (label_injective hs).2
    have src : a.source=b.source := coded
      (a.pads.1.symm.trans ((congrArg (fun w => w++[false,false]) (Prod.mk.inj hv).1).trans b.pads.1))
    have tgt : a.target=b.target := coded
      (a.pads.2.symm.trans ((congrArg (fun w => w++[false,false]) (Prod.mk.inj hv).2).trans b.pads.2))
    exact Subtype.ext ((existsUnique_mark (target_mem b)).unique ⟨src,tgt⟩ ⟨rfl,rfl⟩)
  · rintro ⟨⟨x,y⟩,hx,hy,hw,hi⟩
    obtain ⟨lx,px⟩ := host_iff.mp hx
    obtain ⟨p,rs,hs⟩ := exists_label px
    have adj := (mem_move_words_iff (w:=x) (v:=y) hs).mpr ⟨lx.symm ▸ hy,hw⟩
    obtain ⟨t,ht,hycode⟩ := List.mem_map.mp adj
    obtain ⟨a,hs',ht'⟩ := (existsUnique_mark (s:=(p,rs)) ht).exists
    have hxp : codeWord a.source=x++[false,false] := by rw [hs']; exact hs.symm
    have hyp : codeWord a.target=y++[false,false] := by rw [ht']; exact hycode
    have ax : a.high=x := by simp [Mark.high,hxp]
    have ay : a.low=y := by simp [Mark.low,hyp]
    have an : a.dimension=n := by rw [←a.sizes.1, ax,lx]
    have ad := (orientedAt a).2.2.2
    change imbalance a.dimension a.high a.low = a.imbalance at ad
    rw [an,ax,ay] at ad
    exact ⟨⟨a,an,ad.symm.trans hi⟩,Subtype.ext (Prod.ext ax ay)⟩

theorem edge_mark_card (n d : ℕ) : Nat.card (Edge n d) =
    Nat.card {m : Mark // m.dimension=n ∧ m.imbalance=d} :=
  Nat.card_congr (edgeMarkEquiv n d).symm

theorem no_large_edges {n d : ℕ} (hd : 3<d) : IsEmpty (Edge n d) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨m,_,hm⟩ := (edgeMarkEquiv n d).symm x
  have h := delta_le_three m.tag.side m.left.before (nextGap m.right) m.p m.e m.tag.extra
  change m.imbalance ≤ 3 at h
  omega

theorem high_edge_count {n d : ℕ} (hd : 3<d) : Nat.card (Edge n d)=0 := by
  letI := no_large_edges (n:=n) hd
  exact Nat.card_of_isEmpty

end FibRun.IrregularSeries
