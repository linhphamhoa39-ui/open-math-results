import FibRun.Hamilton.Splice

namespace FibRun.Hamilton.Wiring
open Splice
variable {α β : Type*}

/-- The edges created while visiting the list of (pivot, new endpoint) pairs. -/
def linksFrom (a : α) : List (α × α) → List (α × α)
  | [] => []
  | (p,e)::cs => (a,p)::linksFrom e cs

def finish (a : α) : List (α × α) → α
  | [] => a
  | (_,e)::cs => finish e cs

def newEdges (d : Layout α) : List (α × α) :=
  let A := d.aPrefix.cuts ++ d.aSuffix.cuts
  let B := (d.bPivot,d.bExit)::d.bSuffix.cuts
  linksFrom d.start A ++ linksFrom d.stop B ++ [(finish d.start A,finish d.stop B)]

def ordered (d : Layout α) :=
  d.front.cuts ++ d.middle.cuts ++ [(d.bPivot,d.bExit)]

/-- Both endpoints are counted, with multiplicity even for coincident ports. -/
def mass (f : α → ℕ) : List (α × α) → ℕ
  | [] => 0
  | (a,b)::es => f a + f b + mass f es

@[simp] theorem mass_append (f : α → ℕ) (xs ys : List (α × α)) :
    mass f (xs++ys) = mass f xs + mass f ys := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => cases x; simp [mass,ih,add_assoc]

theorem mass_map (f : α → β) (g : β → ℕ) (xs : List (α × α)) :
    mass g (xs.map (Prod.map f f)) = mass (g∘f) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x; simp [mass,ih]

theorem mass_links (f : α → ℕ) (a : α) (cs : List (α × α)) :
    mass f (linksFrom a cs) + f (finish a cs) = f a + mass f cs := by
  induction cs generalizing a with
  | nil => simp [linksFrom,finish,mass]
  | cons x cs ih => obtain ⟨p,e⟩ := x; simp only [linksFrom,finish,mass]; have := ih e; omega

def Balanced (d : Layout α) : Prop := ∀ f : α → ℕ,
  mass f d.front.cuts + mass f d.middle.cuts =
    mass f d.aPrefix.cuts + mass f d.aSuffix.cuts + mass f d.bSuffix.cuts

theorem mass_newEdges (d : Layout α) (hd : Balanced d) (f : α → ℕ) :
    mass f (newEdges d) = f d.start + f d.stop + mass f (ordered d) := by
  have ha := mass_links f d.start (d.aPrefix.cuts++d.aSuffix.cuts)
  have hb := mass_links f d.stop ((d.bPivot,d.bExit)::d.bSuffix.cuts)
  have hh := hd f
  simp only [mass_append,mass] at ha hb
  simp only [newEdges,ordered,mass_append,mass]; omega

@[simp] theorem links_append (a : α) (cs ds : List (α × α)) :
    linksFrom a (cs++ds) = linksFrom a cs ++ linksFrom (finish a cs) ds := by
  induction cs generalizing a with
  | nil => rfl
  | cons x cs ih => cases x; simp [linksFrom,finish,ih]

@[simp] theorem finish_append (a : α) (cs ds : List (α × α)) :
    finish a (cs++ds) = finish (finish a cs) ds := by
  induction cs generalizing a with
  | nil => rfl
  | cons x cs ih => cases x; simp [finish,ih]

@[simp] theorem finish_cuts (a : α) (s : Strip α) : finish a s.cuts = s.last := by
  induction s generalizing a with
  | cut => rfl
  | append a b ha hb => simp [Strip.cuts,Strip.last,hb]

/-- The coloring respects a set of oriented edges. -/
def mono (f : α → Bool) (es : List (α × α)) := ∀ z∈es, f z.1=f z.2

@[simp] theorem mono_append (f : α → Bool) (xs ys : List (α × α)) :
    mono f (xs++ys) ↔ mono f xs ∧ mono f ys := by
  constructor
  · intro h
    exact ⟨fun p hp => h p (List.mem_append_left _ hp),fun p hp => h p (List.mem_append_right _ hp)⟩
  · rintro ⟨hx,hy⟩ p hp
    exact (List.mem_append.mp hp).elim (hx p) (hy p)

@[simp] theorem mono_cons (f : α → Bool) (u v : α) (xs : List (α × α)) :
    mono f ((u,v)::xs) ↔ f u=f v ∧ mono f xs := by simp [mono]

@[simp] theorem mono_links (f : α → Bool) (a : α) (s : Strip α) :
    mono f (linksFrom a s.cuts) ↔ f a=f s.first ∧ s.compatible f := by
  induction s generalizing a with
  | cut p q => simp [Strip.cuts,Strip.first,Strip.compatible,linksFrom,mono]
  | append a b ha hb => simp [Strip.cuts,Strip.first,Strip.compatible,ha,hb,and_assoc]

/-- Gaps of the old path, including the gap after the final cut. -/
def spans (a : α) (cs : List (α × α)) (b : α) := linksFrom a cs ++ [(finish a cs,b)]

theorem of_color (d : Layout α) (f : α → Bool)
    (ho : mono f (spans d.start (ordered d) d.stop)) (hn : mono f (newEdges d)) :
    d.wired f ∧ f d.stop=f d.bPivot ∧ f d.bPivot=f d.middle.last ∧ f d.bExit=f d.stop := by
  simp [spans,ordered,newEdges,linksFrom,finish,mono_append,mono_cons,mono_links,
    show mono f [] by simp [mono]] at ho hn
  unfold Layout.wired
  grind

end FibRun.Hamilton.Wiring
