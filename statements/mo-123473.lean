import Mathlib

/-!
# Eigenvalues of a directed Laplacian under positive diagonal scaling

Source: https://mathoverflow.net/questions/123473

The question asks for a relation, such as a bound, between the eigenvalues of the
weighted Laplacian of a strongly connected directed graph and those of its product
on the left by a positive diagonal matrix.

For each order k, `main` gives a two-sided bound for the k-th elementary
symmetric sum of the eigenvalues of that product. The comparison factors are
the k-th powers of a positive lower bound and an upper bound on the diagonal.
A disproof would give a directed Laplacian and a scaling that violate one of
these inequalities.

Formalization notes:
* The row Laplacian has nonpositive off-diagonal entries and zero row sums.
  An edge from i to j has positive weight exactly when i differs from j and
  the i,j entry is negative. Strong connectivity is reachability in this relation.
* The diagonal matrix is given by its diagonal function d. The numbers l and u
  can be chosen as its smallest and largest entries.
* The roots of the characteristic polynomial over ℂ give eigenvalues with their
  algebraic multiplicities. The elementary symmetric sums are real by Vieta's
  formula, so the comparison uses their real parts.
-/

namespace OMA.S_mo_123473

open scoped BigOperators

noncomputable def spectralSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (k : ℕ) : ℝ :=
  ((L.map (algebraMap ℝ ℂ)).charpoly.roots.esymm k).re

theorem main : ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (L : Matrix ι ι ℝ) (d : ι → ℝ) (l u : ℝ)
    (hoff : ∀ i j, i ≠ j → L i j ≤ 0)
    (hrow : ∀ i, ∑ j, L i j = 0)
    (hconn : ∀ i j, Relation.ReflTransGen (fun a b => a ≠ b ∧ L a b < 0) i j)
    (hl : 0 < l) (hd : ∀ i, l ≤ d i ∧ d i ≤ u)
    (k : ℕ) (hk : k ≤ Fintype.card ι),
    l ^ k * spectralSum L k ≤ spectralSum (Matrix.diagonal d * L) k ∧
      spectralSum (Matrix.diagonal d * L) k ≤ u ^ k * spectralSum L k := by
  sorry

end OMA.S_mo_123473
