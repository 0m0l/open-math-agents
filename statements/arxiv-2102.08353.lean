import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A lower bound for the multipliers `Λ_{n,j}` in Gang's analysis of mean curvature flow

Source: arXiv:2102.08353 (Z. Gang, on generic singularities of mean curvature flow), the
bound stated right after the proposition estimating the `D³`-terms. With
`Υ_m = {(m + 1 - j/2, j) : j = 0, …, 2m + 2}` and `K = 20m²`, the multiplier
`Λ_{n,j}(y) = -2n/(K + y²) + 2n(n - 1)y²/(K + y²)² + ny²/(K + y²) + j - 1` satisfies
`Λ_{n,j}(y) ≥ m + 1 - 1/20` for every `(n, j) ∈ Υ_m` with `j ≥ m + 2` and every real `y`.
Credit: @yhay81

Conventions. `m ≥ 1` and `j` are natural numbers, `n = m + 1 - j/2` and `K = 20m²` are real.

Stated here: the lower bound `Λ_{n,j}(y) ≥ m + 1 - 1/20` for `1 ≤ m`, `m + 2 ≤ j ≤ 2m + 2`
and all real `y`.

Not stated: the flow, the decomposition producing these multipliers, and the paper's main
theorem on generic singularities.
-/

namespace OMA.S_arxiv_2102_08353

/-- `n = m + 1 - j/2`. -/
noncomputable def nn (m j : ℕ) : ℝ := (m : ℝ) + 1 - (j : ℝ) / 2

/-- `K = 20m²`. -/
noncomputable def KK (m : ℕ) : ℝ := 20 * (m : ℝ) ^ 2

/-- `Λ_{n,j}(y) = -2n/(K + y²) + 2n(n - 1)y²/(K + y²)² + ny²/(K + y²) + j - 1`. -/
noncomputable def Lam (m j : ℕ) (y : ℝ) : ℝ :=
  -2 * nn m j / (KK m + y ^ 2) + 2 * nn m j * (nn m j - 1) * y ^ 2 / (KK m + y ^ 2) ^ 2 +
    nn m j * y ^ 2 / (KK m + y ^ 2) + j - 1

/-- `Λ_{n,j}(y) ≥ m + 1 - 1/20` on the part `j ≥ m + 2` of `Υ_m`. -/
theorem main : ∀ m j : ℕ, 1 ≤ m → m + 2 ≤ j → j ≤ 2 * m + 2 → ∀ y : ℝ,
    (m : ℝ) + 1 - 1 / 20 ≤ Lam m j y := by
  sorry

end OMA.S_arxiv_2102_08353
