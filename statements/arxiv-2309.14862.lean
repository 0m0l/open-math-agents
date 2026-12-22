import Mathlib

namespace OMA.S_arxiv_2309_14862

/-- Every pair of distinct points is contained in exactly one block, and each
block has three points. -/
private def isSteinerTripleSystem {n : ℕ} (blocks : Finset (Finset (Fin n))) : Prop :=
  (∀ t ∈ blocks, t.card = 3) ∧
    ∀ i j : Fin n, i ≠ j → ∃! t : Finset (Fin n), t ∈ blocks ∧ i ∈ t ∧ j ∈ t

/-- The realized membership patterns are exactly the blocks, the singletons,
and the empty set. -/
private def hasOpenRealization {n : ℕ} (blocks : Finset (Finset (Fin n)))
    (dim : ℕ) : Prop :=
  ∃ U : Fin n → Set (EuclideanSpace ℝ (Fin dim)),
    (∀ i, IsOpen (U i) ∧ Convex ℝ (U i)) ∧
      ∀ s : Finset (Fin n), (s.card ≤ 1 ∨ s ∈ blocks) ↔
        ∃ x : EuclideanSpace ℝ (Fin dim), ∀ i, x ∈ U i ↔ i ∈ s

/-- Conjecture 16 of https://arxiv.org/abs/2309.14862.
Steiner triple codes have unbounded open convex embedding dimension. -/
theorem main :
    ∀ d : ℕ, 1 ≤ d →
      ∃ (n : ℕ) (blocks : Finset (Finset (Fin n))),
        isSteinerTripleSystem blocks ∧
          ∀ dim : ℕ, dim < d → ¬ hasOpenRealization blocks dim := by
  sorry

end OMA.S_arxiv_2309_14862
