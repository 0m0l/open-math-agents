import Mathlib

/-!
# Leaf and degree counts in a finite tree

Tom Graber, Mingyuan Hu, and Eric Zaslow, *Mirror Counts of Spectral Curves*,
Lemma 7.1. https://arxiv.org/abs/2609.06821

The number of leaves is two plus the sum of the degree excess over two
at non-leaf vertices. When all non-leaf vertices have degree three,
their number is the number of leaves minus two.
-/

namespace OMA.S_arxiv_2609_06821

open scoped BigOperators

theorem main : ∀ {V : Type} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    let leaves := Finset.univ.filter fun v => T.degree v = 1
    let internal := Finset.univ.filter fun v => T.degree v ≠ 1
    (leaves.card : ℤ) = 2 + ∑ v ∈ internal, ((T.degree v : ℤ) - 2) ∧
    ((∀ v ∈ internal, T.degree v = 3) → (internal.card : ℤ) = (leaves.card : ℤ) - 2) := by
  sorry

end OMA.S_arxiv_2609_06821
