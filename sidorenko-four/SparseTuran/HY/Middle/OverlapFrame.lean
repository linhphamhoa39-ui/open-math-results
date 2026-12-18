import SparseTuran.HY.Middle.PairDegrees

namespace SparseTuran.HY
open Finset Hypergraph
variable {V : Type*} [DecidableEq V]

structure OverlapFrame (H : Hypergraph V) where
  pair : Finset V
  tail : Finset V
  tip : V
  pair_two : pair.card=2
  tail_two : tail.card=2
  apart : Disjoint pair tail
  fresh : tip ∉ pair ∪ tail
  triple : insert tip pair ∈ H.edges
  quad : pair ∪ tail ∈ H.edges

theorem frame_of_overlap {H : Hypergraph V} {a b : Finset V} (ha : a ∈ H.edges)
    (hb : b ∈ H.edges) (sa : a.card=3) (sb : b.card=4) (sc : (a∩b).card=2) :
    Nonempty (OverlapFrame H) := by
  let c := a∩b
  let t := b \ c
  have ac : c ⊆ a := inter_subset_left
  have bc : c ⊆ b := inter_subset_right
  have union := union_sdiff_of_subset bc
  change c∪t=b at union
  have count := card_sdiff_add_card_eq_card ac
  have cnt := card_sdiff_add_card_eq_card bc
  change c.card=2 at sc
  obtain ⟨x,single⟩ := card_eq_one.mp (show (a \ c).card=1 by omega)
  have xa : x ∈ a \ c := single ▸ mem_singleton_self _
  have xb : x ∉ b := fun h => (mem_sdiff.mp xa).2 (mem_inter.mpr ⟨(mem_sdiff.mp xa).1,h⟩)
  have shape : insert x c=a := by
    rw [insert_eq,← single,sdiff_union_of_subset ac]
  exact ⟨⟨c,t,x,sc,by change (b \ c).card=2; omega,(disjoint_left.mpr (fun _ hc ht => (mem_sdiff.mp ht).2 hc)),union ▸ xb,shape ▸ ha,union ▸ hb⟩⟩

namespace OverlapFrame
variable {H : Hypergraph V} (k : OverlapFrame H)

theorem sizes : (insert k.tip k.pair).card=3 ∧ (k.pair∪k.tail).card=4 := by
  have xa : k.tip ∉ k.pair := fun m => k.fresh (mem_union_left _ m)
  simp [xa,k.pair_two,card_union_of_disjoint k.apart,k.tail_two]

theorem intersection : insert k.tip k.pair ∩ (k.pair∪k.tail)=k.pair := by
  ext z
  simp only [mem_inter,mem_insert,mem_union]
  constructor
  · rintro ⟨rfl|h,m⟩
    · exact (k.fresh (mem_union.mpr m)).elim
    · exact h
  · exact fun m => ⟨Or.inr m,Or.inl m⟩

theorem central_pencil (h : MinimalFailure H) (four : FourBoundary H) {v : V} (hv : v ∈ k.pair) :
    H.pencil v={insert k.tip k.pair,k.pair∪k.tail} :=
  mixed_pencil h four k.triple k.quad k.sizes.1 k.sizes.2 (by rw [k.intersection,k.pair_two])
    (by rwa [k.intersection])

def flip (third : insert k.tip k.tail ∈ H.edges) : OverlapFrame H where
  pair := k.tail
  tail := k.pair
  tip := k.tip
  pair_two := k.tail_two
  tail_two := k.pair_two
  apart := k.apart.symm
  fresh := fun v => k.fresh (by rwa [union_comm] at v)
  triple := third
  quad := by rw [union_comm]; exact k.quad

private def singleEdge (d : Finset V) (nonempty : d.Nonempty) : Hypergraph V :=
  ⟨d,{d},fun _ he => mem_singleton.mp he ▸ Subset.rfl,fun _ he => mem_singleton.mp he ▸ nonempty⟩

/-- The two pairs and the tip form precisely the join of two atoms. -/
theorem embedded_join (third : insert k.tip k.tail ∈ H.edges) :
    Embedded H {k.pair∪k.tail,insert k.tip k.pair,insert k.tip k.tail} := by
  let E : Family V := {k.pair∪k.tail,insert k.tip k.pair,insert k.tip k.tail}
  have sub : E ⊆ H.edges := insert_subset k.quad (insert_subset k.triple (singleton_subset_iff.mpr third))
  let B := onSupport E (fun e he => H.nonempty e (sub he))
  let P := singleEdge k.pair (card_pos.mp (by rw [k.pair_two]; decide))
  let Q := singleEdge k.tail (card_pos.mp (by rw [k.tail_two]; decide))
  have join : Join P Q B k.pair k.tail k.tip := by
    refine ⟨k.apart,mem_singleton_self _,mem_singleton_self _,k.pair_two,k.tail_two,k.fresh,?_,?_⟩
    · ext z; simp [B,onSupport,E]; tauto
    · simp [B,onSupport,E,P,Q,singleEdge]
  exact ⟨sub,B,.join (.atom ⟨k.pair,k.pair_two,rfl,rfl⟩) (.atom ⟨k.tail,k.tail_two,rfl,rfl⟩) join,rfl,rfl⟩

theorem no_third (h : MinimalFailure H) (four : FourBoundary H) (third : insert k.tip k.tail ∈ H.edges) :
    False := by
  let E : Family V := {k.pair∪k.tail,insert k.tip k.pair,insert k.tip k.tail}
  have high := four E (k.embedded_join third)
  have tp : k.tip ∈ H.vertices := H.contained _ k.triple (mem_insert_self ..)
  have small := h.admissible.degree k.tip tp
  have sub : boundary H E ⊆ H.pencil k.tip := by
    intro e he
    obtain ⟨outside,touch⟩ := mem_filter.mp he
    obtain ⟨inH,out⟩ := mem_sdiff.mp outside
    obtain ⟨z,ze,zf⟩ := not_disjoint_iff.mp touch
    have gz : z=k.tip ∨ z∈k.pair ∨ z∈k.tail := by
      simp [E,support] at zf
      tauto
    rcases gz with rfl|lp|rt
    · exact mem_filter.mpr ⟨inH,ze⟩
    · have inc : e ∈ H.pencil z := mem_filter.mpr ⟨inH,ze⟩
      rw [k.central_pencil h four lp] at inc
      exact (out (by simp [E] at *; tauto)).elim
    · have inc : e ∈ H.pencil z := mem_filter.mpr ⟨inH,ze⟩
      rw [(k.flip third).central_pencil h four rt] at inc
      change e ∈ {insert k.tip k.tail,k.tail∪k.pair} at inc
      exact (out (by simp [E,union_comm k.tail k.pair] at *; tauto)).elim
  have last := card_le_card sub
  change (H.pencil k.tip).card≤3 at small
  omega

end OverlapFrame
end SparseTuran.HY
