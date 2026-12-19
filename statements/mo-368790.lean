import Mathlib

/-!
# Bounded Boolean-width after edge subdivision and complementation

Source: https://mathoverflow.net/questions/368790/isomorphism-preserving-transformation-graph-to-graph-of-logarithmic-boolean-widt

Scope: the explicitly numbered Question 3 asks for graph classes whose images
under the transformation have bounded Boolean-width. The class here is all
finite forests, including forests with arbitrarily many vertices and without
any bound on vertex degree. Each edge is replaced by a path with `m` private
internal vertices, followed by graph complementation. Every resulting graph
has Boolean-width at most `log₂ 3`, independently of the forest and of `m`.

A rooted binary decomposition has one leaf per graph vertex. The cut at a
subtree is its leaf-label set against its complement. Including the whole
root gives one extra cut of width zero. For an empty graph the width is zero.
-/

namespace OMA.S_mo_368790

universe u

variable {V : Type u}

def cutNeighbors (G : SimpleGraph V) (B X : Set V) : Set V :=
  {b | b ∈ B ∧ ∃ a ∈ X, G.Adj a b}

def cutUnions (G : SimpleGraph V) (A B : Set V) : Set (Set V) :=
  {Y | ∃ X ⊆ A, cutNeighbors G B X = Y}

/-- A rooted binary leaf decomposition, before enforcing that labels are unique. -/
inductive Layout (V : Type u) where
  | leaf (label : V)
  | fork (left right : Layout V)

namespace Layout

def labels : Layout V → Set V
  | .leaf a => {a}
  | .fork l r => l.labels ∪ r.labels

def cuts : Layout V → Set (Set V)
  | .leaf a => {{a}}
  | .fork l r => insert (l.labels ∪ r.labels) (l.cuts ∪ r.cuts)

def valid : Layout V → Prop
  | .leaf _ => True
  | .fork l r => l.valid ∧ r.valid ∧ Disjoint l.labels r.labels

end Layout

noncomputable def rootOfComponent (G : SimpleGraph V) (c : G.ConnectedComponent) : V :=
  c.nonempty_supp.some

noncomputable def root (G : SimpleGraph V) (v : V) : V :=
  rootOfComponent G (G.connectedComponentMk v)

noncomputable def depth (G : SimpleGraph V) (v : V) : ℕ :=
  G.dist (root G v) v

/-- The canonical indexing of edges directed from a child toward its parent. -/
abbrev DownEdge (G : SimpleGraph V) :=
  {e : V × V // G.Adj e.1 e.2 ∧ depth G e.2 < depth G e.1}

abbrev SubdivisionVertex (G : SimpleGraph V) (m : ℕ) :=
  V ⊕ (DownEdge G × Fin m)

/-- An arc of the edge-replacement paths, directed towards the parent. The private
vertices of an edge are labelled by their distance from its lower endpoint minus one. -/
def subdivisionArc (G : SimpleGraph V) (m : ℕ) :
    SubdivisionVertex G m → SubdivisionVertex G m → Prop
  | .inl a, .inl b => m = 0 ∧ G.Adj a b ∧ depth G b < depth G a
  | .inl a, .inr (e, j) => a = e.val.1 ∧ j.val + 1 = m
  | .inr (e, i), .inl b => b = e.val.2 ∧ i.val = 0
  | .inr (e, i), .inr (f, j) => e = f ∧ j.val + 1 = i.val

noncomputable def subdivision (G : SimpleGraph V) (m : ℕ) :
    SimpleGraph (SubdivisionVertex G m) where
  Adj x y := subdivisionArc G m x y ∨ subdivisionArc G m y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by
    intro x hx
    have h := hx.elim id id
    rcases x with a | ⟨e, i⟩
    · exact (lt_irrefl _) h.2.2
    · have := h.2
      omega⟩

def hasBooleanWidthAtMost (G : SimpleGraph V) (k : ℝ) : Prop :=
  (IsEmpty V ∧ 0 ≤ k) ∨
    ∃ t : Layout V, t.valid ∧ t.labels = Set.univ ∧
      ∀ A ∈ t.cuts, Real.logb 2 ((cutUnions G A Aᶜ).ncard : ℝ) ≤ k

theorem main :
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.IsAcyclic →
      ∀ m : ℕ, 0 < m → hasBooleanWidthAtMost (subdivision G m)ᶜ (Real.logb 2 3) := by
  sorry

end OMA.S_mo_368790
