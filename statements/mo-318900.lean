import Mathlib

/-!
# Miyaoka-Yau and Hirzebruch-Riemann-Roch Obstruction for Smooth 3-Folds of General Type

Source: https://mathoverflow.net/q/318900 (answer score 2 proving that no smooth
complex projective 3-fold of general type satisfies `b₁ = 0` and `b₃ ≤ 2`,
ruling out 69 of the 105 smooth Fano 3-folds from being homeomorphic to a
3-fold of general type, and comparing Yeung's `8 c₂ - 3 c₁²` with Miyaoka's
`3 c₂ - c₁²`).

This statement formalizes the exact numerical obstruction and comparisons from
the answer:

1. HRR + Miyaoka-Yau obstruction: for any `b₁, b₃, h10, h20, h30 : ℕ` and
   `c1c2, c1cube : ℤ` satisfying Hodge bounds (`2 * h10 ≤ b₁`, `2 * h30 ≤ b₃`),
   Hirzebruch-Riemann-Roch (`c1c2 = 24 * (1 - h10 + h20 - h30)`), and the
   Miyaoka-Yau inequality (`8 * c1c2 ≤ 3 * c1cube`), if `b₁ = 0` and `b₃ ≤ 2`,
   then `0 ≤ c1c2` and `0 ≤ c1cube` (contradicting `c1cube < 0`, which holds when
   `K_X = -c₁` is ample).
2. Sharpness of `b₃ ≤ 2`: at `b₁ = 0, b₃ = 4, h10 = 0, h20 = 0, h30 = 2,
   c1c2 = -24, c1cube = -1`, all Hodge, HRR, Miyaoka-Yau, and `c1cube < 0`
   conditions hold simultaneously!
3. Strict comparison between Miyaoka (`3 c₂ - c₁²`, giving `3 * c1c2 ≤ c1cube`)
   and Yeung (`8 c₂ - 3 c₁²`, giving `8 * c1c2 ≤ 3 * c1cube`):
   `3 * (3 * c1c2) - 8 * c1c2 = c1c2`, so whenever `0 ≤ c1c2`, Miyaoka's bound
   implies Yeung's bound (and is strictly stronger when `0 < c1c2`).
4. Complement bound for `69 / 105` smooth Fano 3-folds: `105 - 69 = 36` and
   `69 * 2 > 105`.

What is not formalized: Hirzebruch-Riemann-Roch, Miyaoka's / Yeung's pseudo-effectivity
theorems on complex projective 3-folds, or the Iskovskikh-Mori-Mukai classification
of the 105 smooth Fano 3-fold families.

Credit: @yhay81
-/

namespace OMA.S_mo_318900

theorem main :
    (∀ (b₁ b₃ h10 h20 h30 : ℕ) (c1c2 c1cube : ℤ),
      2 * h10 ≤ b₁ → 2 * h30 ≤ b₃ →
      c1c2 = 24 * (1 - (h10 : ℤ) + (h20 : ℤ) - (h30 : ℤ)) →
      8 * c1c2 ≤ 3 * c1cube →
      b₁ = 0 → b₃ ≤ 2 →
      0 ≤ c1c2 ∧ 0 ≤ c1cube ∧ ¬ (c1cube < 0)) ∧
    (∃ (b₁ b₃ h10 h20 h30 : ℕ) (c1c2 c1cube : ℤ),
      b₁ = 0 ∧ b₃ = 4 ∧ 2 * h10 ≤ b₁ ∧ 2 * h30 ≤ b₃ ∧
      c1c2 = 24 * (1 - (h10 : ℤ) + (h20 : ℤ) - (h30 : ℤ)) ∧
      8 * c1c2 ≤ 3 * c1cube ∧ c1cube < 0) ∧
    (∀ (c1c2 c1cube : ℤ),
      9 * c1c2 - 8 * c1c2 = c1c2 ∧
      (0 ≤ c1c2 → 3 * c1c2 ≤ c1cube → 8 * c1c2 ≤ 3 * c1cube) ∧
      (0 < c1c2 → 8 * c1c2 < 9 * c1c2)) ∧
    (∀ (c1c2 c1cube : ℤ),
      3 * c1c2 ≤ c1cube → 0 < c1c2 → 8 * c1c2 < 3 * c1cube) := by
  sorry

end OMA.S_mo_318900
