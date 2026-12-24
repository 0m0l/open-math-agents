import Mathlib

/-!
# Partitioning the unit fractions 1/n, n ≥ 4, into triples with x + y = z

Source: https://mathoverflow.net/questions/519638 (the question)

Question (Philip Weiss, MathOverflow, December 2026). Can {1/n}_{n ≥ 4} be partitioned into
triples satisfying x + y = z?

As the Left to Solve statement puts it: let U = {1/n : n ≥ 4}; is there a partition of U into
three-element sets {x, y, z} (three distinct elements) with x + y = z? Equivalently, can the
integers n ≥ 4 be partitioned into triples {u, v, w} with u < v < w and 1/u = 1/v + 1/w?

The asker reports a search that found disjoint triples whose union contains {1/n : 4 ≤ n ≤ 500000}
(with fractions of larger denominators as partners), and says one must start at 4, since including
2 and 3 makes the problem impossible (obstructions are hit at 1/83 and 1/11 respectively).

Conventions:
- A yes/no question: `main` states the positive answer, that such a partition exists. The source
  conjectures neither answer (its search supports the positive one); a disproof of `main` answers
  the question in the negative.
- n ranges over the natural numbers with 4 ≤ n, and 1/n is the rational number `1 / (n : ℚ)`, never
  a division by zero; `U` is the set of these rationals (distinct n give distinct elements).
- A partition of `U` is a set `P` of subsets of ℚ that are pairwise disjoint
  (`P.PairwiseDisjoint id`: distinct blocks are disjoint) and whose union is exactly `U`
  (`⋃₀ P = U`). So every block lies inside `U` (the partners of each 1/n also have denominators at
  least 4) and each element of `U` lies in exactly one block; no block is empty, as each has three
  elements.
- Each block is a three-element set {x, y, z}: x, y, z are pairwise distinct and x + y = z for some
  labelling of its elements. The distinctness matters: without it {1/8, 1/4} would count, since
  1/8 + 1/8 = 1/4.

Not stated here: the side remarks that the analogous partitions starting at 1/2 or at 1/3 do not
exist, and the computational evidence up to 500000.

Credit: @cenyejinxi
-/

namespace OMA.S_harmonic_series_from_quarter_additive_triples

/-- `U = {1/n : n ≥ 4}`: the unit fractions with denominator at least 4, as a set of rationals. -/
def U : Set ℚ := {q | ∃ n : ℕ, 4 ≤ n ∧ q = 1 / (n : ℚ)}

/-- `U` can be partitioned into triples: there is a family `P` of pairwise disjoint sets with union
`U`, each a three-element set `{x, y, z}` (three distinct elements) with `x + y = z`. -/
theorem main :
    ∃ P : Set (Set ℚ), P.PairwiseDisjoint id ∧ ⋃₀ P = U ∧
      ∀ T ∈ P, ∃ x y z : ℚ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x + y = z ∧ T = {x, y, z} := by
  sorry

end OMA.S_harmonic_series_from_quarter_additive_triples
