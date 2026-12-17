import Mathlib

/-!
# Hartsfield–Ringel antimagic graph conjecture

Source: https://arxiv.org/abs/2603.02956
Credit: @uwe-schwarz

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_hartsfield_ringel_antimagic_conjecture

open Classical in
/-- An antimagic labelling of a finite simple graph `G` with `m` edges: a map on (unordered)
pairs of vertices that restricts to a bijection from the edge set of `G` onto the labels
`1, …, m`, such that the vertex sums (the sum of the labels of the edges incident to a vertex)
are pairwise distinct. -/
def IsAntimagicLabelling {V : Type*} [Fintype V] (G : SimpleGraph V) (l : Sym2 V → ℕ) : Prop :=
  Set.BijOn l G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
    ∀ u v : V, u ≠ v →
      (∑ e ∈ G.incidenceFinset u, l e) ≠ (∑ e ∈ G.incidenceFinset v, l e)

/-- A finite simple graph is antimagic if it admits an antimagic labelling. -/
def Antimagic {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ l, IsAntimagicLabelling G l

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Hartsfield–Ringel antimagic graph conjecture: every connected finite simple graph other than
the complete graph `K₂` on two vertices is antimagic. -/
theorem main : G.Connected →
    ¬ Nonempty (SimpleGraph.Iso G (⊤ : SimpleGraph (Fin 2))) → Antimagic G := by
  sorry

end OMA.S_hartsfield_ringel_antimagic_conjecture
