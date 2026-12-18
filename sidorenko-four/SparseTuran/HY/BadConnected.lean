import SparseTuran.HY.Correction

namespace SparseTuran.HY

open Finset
variable {V : Type*} [DecidableEq V]

/-- Each old edge lies inside a new edge after a fork. -/
theorem Fork.enlarge {P H : Hypergraph V} {e : Finset V} {x y : V}
    (op : Fork P H e x y) {d : Finset V} (hd : d ∈ P.edges) :
    ∃ g ∈ H.edges, d ⊆ g := by
  by_cases he : d = e
  · exact ⟨insert x e,by simp [op.edges],he ▸ subset_insert ..⟩
  · exact ⟨d,by simp [op.edges,hd,he],Subset.rfl⟩

private lemma Join.enlarge {P Q H : Hypergraph V} {e f : Finset V} {x : V}
    (op : Join P Q H e f x) {d : Finset V} (hd : d ∈ P.edges ∨ d ∈ Q.edges) :
    ∃ g ∈ H.edges, d ⊆ g := by
  rcases hd with hl|hr
  · by_cases he : d = e
    · exact ⟨insert x e,by simp [op.edges],he ▸ subset_insert ..⟩
    · exact ⟨d,by simp [op.edges,hl,he],Subset.rfl⟩
  · by_cases he : d = f
    · exact ⟨insert x f,by simp [op.edges],he ▸ subset_insert ..⟩
    · exact ⟨d,by simp [op.edges,hr,he],Subset.rfl⟩

/-- The bad family contains no isolated points. -/
theorem Bad.on_edge {H : Hypergraph V} (h : Bad H) :
    ∀ z ∈ H.vertices, ∃ e ∈ H.edges, z ∈ e := by
  induction h with
  | atom ha =>
    obtain ⟨e,_,hv,hE⟩ := ha
    intro z hz
    exact ⟨e,by simp [hE],hv ▸ hz⟩
  | @fork P H e x y _ op ih =>
    intro z hz
    rw [op.vertices] at hz
    simp only [mem_insert] at hz
    rcases hz with rfl|rfl|ho
    · exact ⟨{z,y},by simp [op.edges],by simp⟩
    · exact ⟨{x,z},by simp [op.edges],by simp⟩
    · obtain ⟨d,hd,zd⟩ := ih _ ho
      obtain ⟨g,hg,sub⟩ := op.enlarge hd
      exact ⟨g,hg,sub zd⟩
  | @join P Q H e f x _ _ op ihp ihq =>
    intro z hz
    rw [op.vertices] at hz
    simp only [mem_insert,mem_union] at hz
    rcases hz with rfl|hp|hq
    · exact ⟨insert z e,by simp [op.edges],by simp⟩
    · obtain ⟨d,hd,zd⟩ := ihp _ hp
      obtain ⟨g,hg,sub⟩ := op.enlarge (Or.inl hd)
      exact ⟨g,hg,sub zd⟩
    · obtain ⟨d,hd,zd⟩ := ihq _ hq
      obtain ⟨g,hg,sub⟩ := op.enlarge (Or.inr hd)
      exact ⟨g,hg,sub zd⟩

theorem Bad.full_support {H : Hypergraph V} (h : Bad H) : H.vertices = support H.edges := by
  ext z
  constructor
  · exact fun hz => mem_biUnion.mpr (h.on_edge z hz)
  · intro hz
    obtain ⟨e,he,ze⟩ := mem_biUnion.mp hz
    exact H.contained _ he ze

/-- An edge-constant color is constant over a connected hypergraph. -/
def EdgeConstant (H : Hypergraph V) (C : V → Prop) : Prop :=
  ∀ e ∈ H.edges, ∀ a ∈ e, ∀ b ∈ e, C a ↔ C b

def Connected (H : Hypergraph V) : Prop :=
  ∀ C : V → Prop, EdgeConstant H C → ∀ a ∈ H.vertices, ∀ b ∈ H.vertices, C a ↔ C b

omit [DecidableEq V] in
private lemma EdgeConstant.inherit {P H : Hypergraph V} {C : V → Prop}
    (hc : EdgeConstant H C) (inc : ∀ d ∈ P.edges, ∃ g ∈ H.edges, d ⊆ g) : EdgeConstant P C := by
  intro d hd a ha b hb
  obtain ⟨g,hg,sub⟩ := inc d hd
  exact hc g hg a (sub ha) b (sub hb)

/-- Bad subgraphs in separate connected components cannot overlap. -/
theorem Bad.connected {H : Hypergraph V} (h : Bad H) : Connected H := by
  induction h with
  | atom ha =>
    obtain ⟨e,_,hv,hE⟩ := ha
    intro C hc a ha b hb
    exact hc e (by simp [hE]) a (hv ▸ ha) b (hv ▸ hb)
  | @fork P H e x y hp op ih =>
    intro C hc
    have prior := ih C (hc.inherit fun _ hg => op.enlarge hg)
    obtain ⟨u,hu⟩ := P.nonempty e op.member
    have uv := P.contained e op.member hu
    have anchor (a : V) (ha : a ∈ H.vertices) : C a ↔ C u := by
      rw [op.vertices] at ha
      simp only [mem_insert] at ha
      rcases ha with rfl|rfl|ha
      · exact hc (insert a e) (by simp [op.edges]) a (by simp) u (mem_insert_of_mem hu)
      · exact hc (insert a e) (by simp [op.edges]) a (by simp) u (mem_insert_of_mem hu)
      · exact prior a ha u uv
    exact fun a ha b hb => (anchor a ha).trans (anchor b hb).symm
  | @join P Q H e f x hp hq op ihp ihq =>
    intro C hc
    have left := ihp C (hc.inherit fun _ hg => op.enlarge (Or.inl hg))
    have right := ihq C (hc.inherit fun _ hg => op.enlarge (Or.inr hg))
    obtain ⟨u,hu⟩ := P.nonempty e op.left_mem
    obtain ⟨v,hv⟩ := Q.nonempty f op.right_mem
    have anchor (a : V) (ha : a ∈ H.vertices) : C a ↔ C x := by
      rw [op.vertices] at ha
      simp only [mem_insert,mem_union] at ha
      rcases ha with rfl|ha|ha
      · rfl
      · exact (left a ha u (P.contained _ op.left_mem hu)).trans
          (hc (insert x e) (by simp [op.edges]) u (mem_insert_of_mem hu) x (by simp))
      · exact (right a ha v (Q.contained _ op.right_mem hv)).trans
          (hc (insert x f) (by simp [op.edges]) v (mem_insert_of_mem hv) x (by simp))
    exact fun a ha b hb => (anchor a ha).trans (anchor b hb).symm

end SparseTuran.HY
