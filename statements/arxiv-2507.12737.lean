import Mathlib

/-! The planar maximum-degree-six case of the Total Coloring Conjecture, singled
out by Su, Fang and Zhu in arXiv:2507.12737. -/

namespace OMA.S_arxiv_2507_12737

/-- Index each undirected edge once, from the smaller to the larger vertex. -/
def DrawingEdge {n : ℕ} (G : SimpleGraph (Fin n)) :=
  {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2}

/-- A planar drawing represents every edge by a simple arc. The arc interiors
avoid all vertices and are pairwise disjoint. This is the drawing model used
in the accepted OMA statement `opg-degenerate-colorings-of-planar-graphs`. -/
def Planar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ pos : Fin n → ℝ × ℝ, Function.Injective pos ∧
    ∃ arc : DrawingEdge G → ℝ → ℝ × ℝ,
      (∀ e, ContinuousOn (arc e) (Set.Icc 0 1) ∧ Set.InjOn (arc e) (Set.Icc 0 1) ∧
        arc e 0 = pos e.val.1 ∧ arc e 1 = pos e.val.2) ∧
      (∀ e v, pos v ∉ arc e '' Set.Ioo 0 1) ∧
      (∀ e f, e ≠ f → Disjoint (arc e '' Set.Ioo 0 1) (arc f '' Set.Ioo 0 1))

/-- A shared palette for the vertices and edges, with the three conflict rules
of `SimpleGraph.IsTotalColoring` from FormalConjecturesForMathlib. -/
def IsTotalColoring {V : Type*} {C : Type*} (G : SimpleGraph V)
    (color : V ⊕ G.edgeSet → C) : Prop :=
  (∀ u v, G.Adj u v → color (Sum.inl u) ≠ color (Sum.inl v)) ∧
  (∀ e f : G.edgeSet, e ≠ f → (∃ v, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) →
    color (Sum.inr e) ≠ color (Sum.inr f)) ∧
  (∀ (v : V) (e : G.edgeSet), v ∈ (e : Sym2 V) → color (Sum.inl v) ≠ color (Sum.inr e))

/-- Every finite simple planar graph of maximum degree six admits a total
coloring with at most eight colors. -/
theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Planar G → G.maxDegree = 6 → ∃ color : Fin n ⊕ G.edgeSet → Fin 8, IsTotalColoring G color := by
  sorry

end OMA.S_arxiv_2507_12737
