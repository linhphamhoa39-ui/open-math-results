import SparseTuran.HY.Prelinear.Join

namespace SparseTuran.HY.Prelinear

open Finset Terminal

variable {V : Type*} [DecidableEq V] {H : Hypergraph V}

/-- The three old edges at each end of a shared pair. -/
structure Cross (H : Hypergraph V) where
  u : V
  v : V
  a : Finset V
  b : Finset V
  f : Finset V
  g : Finset V
  uv : u ≠ v
  ha : a ∈ H.edges
  hb : b ∈ H.edges
  hf : f ∈ H.edges
  hg : g ∈ H.edges
  sa : a.card = 4
  sb : b.card = 4
  ab : a ≠ b
  fa : f ≠ a
  fb : f ≠ b
  ga : g ≠ a
  gb : g ≠ b
  fg : f ≠ g
  ua : u ∈ a
  ub : u ∈ b
  va : v ∈ a
  vb : v ∈ b
  uf : u ∈ f
  vg : v ∈ g
  pu : H.pencil u = {a,b,f}
  pv : H.pencil v = {a,b,g}

def Cross.swap (c : Cross H) : Cross H where
  u := c.v; v := c.u; a := c.a; b := c.b; f := c.g; g := c.f
  uv := c.uv.symm; ha := c.ha; hb := c.hb; hf := c.hg; hg := c.hf
  sa := c.sa; sb := c.sb; ab := c.ab; fa := c.ga; fb := c.gb; ga := c.fa; gb := c.fb
  fg := c.fg.symm; ua := c.va; ub := c.vb; va := c.ua; vb := c.ub
  uf := c.vg; vg := c.uf; pu := c.pv; pv := c.pu

/-- Switch one point of the larger third edge into the smaller one. Either
the new edge is hit at its new point or at an old one, so one point lifts. -/
theorem Cross.contradiction (c : Cross H) (fail : MinimalFailure H) (sz : LegalSizes H)
    (noBad : NoBad H) (thin : MixedThin H) (gap : PairGap H)
    (order : c.g.card ≤ c.f.card) : False := by
  classical
  have outside := third_ne_cases c.pu c.pv c.hf c.hg c.fa c.fb c.ga c.gb c.fg
  have away : ∃ w ∈ c.g.erase c.v, w ∉ c.f := by
    by_contra! all
    have sub : c.g.erase c.v ⊆ c.g ∩ c.f := fun z hz =>
      mem_inter.mpr ⟨(mem_erase.mp hz).2,all z hz⟩
    have haveGap := gap c.g c.hg c.f c.hf c.fg.symm
    have lc := card_le_card sub
    have cnt := card_erase_add_one c.vg
    omega
  obtain ⟨w,wm,wf⟩ := away
  obtain ⟨wv,wg⟩ := mem_erase.mp wm
  have wu : w ≠ c.u := fun eq => outside.1 (eq ▸ wg)
  let S : Finset V := {c.u,c.v}
  let e := insert w (c.f.erase c.u)
  let O := lost H S
  have os : O = {c.a,c.b,c.f,c.g} := by
    rw [show O = lost H {c.u,c.v} from rfl,lost_two,c.pu,c.pv]
    ext d
    simp
  have wf' : w ∉ c.f.erase c.u := fun m => wf (mem_of_mem_erase m)
  have es : e.card = c.f.card := by
    change (insert w (c.f.erase c.u)).card = _
    rw [card_insert_of_not_mem wf']
    exact card_erase_add_one c.uf
  have fresh : e ⊆ H.vertices \ S := by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact mem_sdiff.mpr ⟨H.contained _ c.hg wg,by simp [S,wu,wv]⟩
    · obtain ⟨zu,zf⟩ := mem_erase.mp hz
      have zv : z ≠ c.v := fun eq => outside.2 (eq ▸ zf)
      exact mem_sdiff.mpr ⟨H.contained _ c.hf zf,by simp [S,zu,zv]⟩
  have sv : S ⊆ H.vertices := (insert_subset_iff.mpr ⟨c.ua,singleton_subset_iff.mpr c.va⟩).trans
    (H.contained _ c.ha)
  have og : O ⊆ H.edges := sdiff_subset
  let patch : Patch H := {
    vertices := S, old := O, add := {e}, within := sv, oldSub := og
    keepSupported := by
      intro d hd
      have dh := (mem_sdiff.mp hd).1
      apply Classical.byContradiction
      intro h
      exact (mem_sdiff.mp hd).2 (mem_sdiff.mpr ⟨dh,fun live => h (mem_filter.mp live).2⟩)
    addSupported := by intro d hd; exact (mem_singleton.mp hd).symm ▸ fresh
    addNonempty := by intro d hd; exact (mem_singleton.mp hd).symm ▸ insert_nonempty w _ }
  have fr := sz c.f c.hf
  have gr := sz c.g c.hg
  have admiss := patch.admissible fail.admissible (by
    intro d hd
    obtain rfl := mem_singleton.mp hd
    omega) (by
    intro z _
    change (({e} : Family V).filter (z ∈ ·)).card ≤ (O.filter (z ∈ ·)).card
    by_cases ze : z ∈ e
    · rw [filter_singleton,if_pos ze,card_singleton]
      apply card_pos.mpr
      rcases mem_insert.mp ze with rfl|m
      · exact ⟨c.g,mem_filter.mpr ⟨by simp [os],wg⟩⟩
      · exact ⟨c.f,mem_filter.mpr ⟨by simp [os],(mem_erase.mp m).2⟩⟩
    · simp [filter_singleton,ze])
  have extend := patch.lift (k:=1) (by
    intro T hit
    obtain ⟨z,ze,zt⟩ := hit e (mem_singleton_self _)
    have select (p : V) (left : p ∈ c.a) (right : p ∈ c.b)
        (fh : ∃ x ∈ c.f, x ∈ T∪{p}) (gh : ∃ x ∈ c.g, x ∈ T∪{p}) :
        ∃ U : Finset V, U.card ≤ 1 ∧ Hits O (T∪U) := by
      refine ⟨{p},by simp,?_⟩
      intro d hd
      rw [os] at hd
      simp only [mem_insert,mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl
      · exact ⟨p,left,by simp⟩
      · exact ⟨p,right,by simp⟩
      · exact fh
      · exact gh
    rcases mem_insert.mp ze with rfl|old
    · exact select c.u c.ua c.ub ⟨_,c.uf,by simp⟩ ⟨_,wg,mem_union_left _ zt⟩
    · exact select c.v c.va c.vb ⟨z,(mem_erase.mp old).2,mem_union_left _ zt⟩ ⟨_,c.vg,by simp⟩)
  have source : patch.graph.edges ⊆ insert e H.edges := by
    intro d hd
    rcases mem_union.mp hd with old|new
    · exact mem_insert_of_mem (mem_sdiff.mp old).1
    · exact mem_insert.mpr (Or.inl (mem_singleton.mp new))
  have two : 2*b0 patch.graph + b1 patch.graph ≤ 2 := by
    have credit := correction_at_most (H:=patch.graph) ({e} : Family V) (by
      intro F emb
      apply Classical.byContradiction
      intro missing
      have old : F ⊆ H.edges := by
        intro d hd
        rcases mem_insert.mp (source (emb.1 hd)) with rfl|old
        · exact (missing ⟨_,mem_inter.mpr ⟨hd,mem_singleton_self _⟩⟩).elim
        · exact old
      exact noBad F ⟨old,emb.2⟩)
    simpa using credit
  have budget : 24 + (2*b0 patch.graph + b1 patch.graph) ≤ 20 + edgeWeight c.g.card := by
    rcases gr with gt|gq
    · simp [gt,edgeWeight]; omega
    · have fq : c.f.card = 4 := by omega
      have clear := (swap_quad_no_bad (K:=patch.graph) sz thin c.hf fq (es.trans fq) source).zero
      simp [clear,gq,edgeWeight]
  apply patch.contradiction fail admiss extend
  · change ({e} : Family V).card < O.card + S.card
    simp [S,c.uv]
  · change 24*1 + edgeSum {e} + _ ≤ 6*S.card + edgeSum O
    simp [os,S,c.uv,edgeSum,c.ab,c.fa.symm,c.fb.symm,c.ga.symm,c.gb.symm,c.fg,
      c.sa,c.sb,es,edgeWeight] at budget ⊢
    omega

end SparseTuran.HY.Prelinear
