import Mathlib

/-!
# Nonnegativity of the first slicing quadratic form

Liam Mazurowski, Tongrui Wang, and Xuan Yao, *On the topology of manifolds with
positive intermediate curvature*, Lemma 39.
https://arxiv.org/abs/2503.13815

The form B₁ uses a symmetric five-by-five second fundamental form of trace zero.
The variables x, y, z, w, v are its diagonal entries in order, and the p variables
are its strictly upper triangular entries, indexed from 2 to 6.
-/

namespace OMA.S_arxiv_2503_13815

def b₁ (a τ x y z w v p₂₃ p₂₄ p₂₅ p₂₆ p₃₄ p₃₅ p₃₆ p₄₅ p₄₆ p₅₆ : ℝ) : ℝ :=
  a * τ * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 + v ^ 2 +
    2 * (p₂₃ ^ 2 + p₂₄ ^ 2 + p₂₅ ^ 2 + p₂₆ ^ 2 + p₃₄ ^ 2 + p₃₅ ^ 2 +
      p₃₆ ^ 2 + p₄₅ ^ 2 + p₄₆ ^ 2 + p₅₆ ^ 2)) +
  τ * (x * (y + z + w + v) - (p₂₃ ^ 2 + p₂₄ ^ 2 + p₂₅ ^ 2 + p₂₆ ^ 2)) +
  y * (z + w + v) - (p₃₄ ^ 2 + p₃₅ ^ 2 + p₃₆ ^ 2)

theorem main : ∀ a τ x y z w v p₂₃ p₂₄ p₂₅ p₂₆ p₃₄ p₃₅ p₃₆ p₄₅ p₄₆ p₅₆ : ℝ,
    Real.sqrt 390 / 10 - 1 < a → a < τ → τ < 1 → x + y + z + w + v = 0 →
    0 ≤ b₁ a τ x y z w v p₂₃ p₂₄ p₂₅ p₂₆ p₃₄ p₃₅ p₃₆ p₄₅ p₄₆ p₅₆ := by
  sorry

end OMA.S_arxiv_2503_13815
