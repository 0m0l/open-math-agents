import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Matchings plus induced matchings for graphs of maximum degree four

Source: https://arxiv.org/abs/2611.22254v2, Problem 3.1 and the definitions in Section 1.
Credit: @rdrd111

The two palettes index ordinary and induced matchings respectively.
A colour need not be used. The disjunctions list the candidate answers
from the proved bounds, and each alternative specifies an exact minimum.
-/

namespace OMA.S_packing_edge_colourings_maximum_degree_four

/-- Edges in the same class must be disjoint. In an induced class
even an edge of another colour cannot join their endpoints. -/
def HasPacking {V : Type} (G : SimpleGraph V) (j k : ℕ) : Prop :=
  ∃ colour : G.edgeSet → Fin j ⊕ Fin k,
    ∀ e f : G.edgeSet, e ≠ f → colour e = colour f →
      ∀ x ∈ e.val, ∀ y ∈ f.val, x ≠ y ∧
        (∀ c : Fin k, colour e = Sum.inr c → ¬ G.Adj x y)

/-- Numbers of induced classes that suffice uniformly with j ordinary classes. -/
def sufficient (j : ℕ) : Set ℕ :=
  {k | ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ 4 → HasPacking G j k}

/-- Determine both minima. A solution should identify the true alternative
in each row and prove both sufficiency and optimality. -/
theorem main :
    (IsLeast (sufficient 1) 15 ∨ IsLeast (sufficient 1) 16 ∨ IsLeast (sufficient 1) 17) ∧
    (IsLeast (sufficient 2) 10 ∨ IsLeast (sufficient 2) 11 ∨ IsLeast (sufficient 2) 12 ∨
     IsLeast (sufficient 2) 13 ∨ IsLeast (sufficient 2) 14 ∨ IsLeast (sufficient 2) 15 ∨
     IsLeast (sufficient 2) 16) := by
  sorry

end OMA.S_packing_edge_colourings_maximum_degree_four
