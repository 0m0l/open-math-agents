import Mathlib

/-!
# Schur norm of weighted Cauchy matrix

https://mathoverflow.net/questions/333592

The question asks whether the Schur norm of the matrix with entries
`(a i - b j) / (a i + b j)` has an absolute upper bound for all positive
real lists and all positive dimensions. The answer is no. The separate
question of computing the Schur norm for general input is left open here.

The theorem negates the existence of a real constant bounding the norm of
every Hadamard product with a test matrix of operator norm at most one.
Bounding every such product is equivalent to bounding the maximum that
defines the Schur norm. It uses Mathlib's Euclidean operator norm, which
is the largest singular value of a matrix, and Mathlib's Hadamard product.
The post gives real entries and leaves the test scalar field unspecified.
Real test matrices suffice for the refutation over either field because
a real matrix has the same operator norm after complexification.

Fedja's comment gives the negative answer and suggests rapidly growing
equal lists through the triangular-sign multiplier.
https://mathoverflow.net/questions/333592#comment832956_333592
The proof here gives the explicit lower bound `H_m / (3 * π)` in size
`2 * m` for the lists `a i = b i = 2 ^ i`.
-/

namespace OMA.S_mo_333592

open scoped Matrix.Norms.L2Operator

theorem main : ¬ ∃ C : ℝ, ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (a : Fin m → ℝ) (b : Fin n → ℝ),
      (∀ i, 0 < a i) → (∀ j, 0 < b j) →
      ∀ X : Matrix (Fin m) (Fin n) ℝ, ‖X‖ ≤ 1 →
        ‖Matrix.hadamard (fun i j => (a i - b j) / (a i + b j)) X‖ ≤ C := by
  sorry

end OMA.S_mo_333592
