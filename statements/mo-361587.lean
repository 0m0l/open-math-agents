import Mathlib

/-!
# Least Euclidean dimension for snowflaked distances on the line
Source: https://mathoverflow.net/questions/361587

For `n` real numbers and `0 < δ < 1`, the question asks for the least `s` such that
all tuples admit points in `ℝ^s` with squared distances `|xᵢ - xⱼ| ^ δ`. The least
such `s` is `n - 1` for each positive `n`. The right side of the equivalence expresses
realizability for every tuple, with the standard Euclidean norm on `EuclideanSpace`.
The comments suggest a Gram matrix argument and an upper bound of `n` but give no
proof of the exact threshold.
-/

namespace OMA.S_mo_361587

theorem main :
    ∀ (n s : ℕ) (δ : ℝ), 0 < n → 0 < δ → δ < 1 →
      (n - 1 ≤ s ↔ ∀ x : Fin n → ℝ,
        ∃ ξ : Fin n → EuclideanSpace ℝ (Fin s),
          ∀ i j : Fin n, |x i - x j| ^ δ = ‖ξ i - ξ j‖ ^ 2) := by
  sorry

end OMA.S_mo_361587
