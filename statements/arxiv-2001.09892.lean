import Mathlib

/-!
# An explicit integral from the asymptotics of the fractional `p`-Laplacian

Source: arXiv:2001.09892 (Bucur–Squassina, an asymptotic expansion for the fractional
`p`-Laplacian), first item of the auxiliary proposition, with the closed form computed in its
proof: for `s ∈ (0, 1)` and `r ∈ (0, 1)`,
`∫₁^{1/r} t ((t² - 1)^(-s) - t^(-2s)) dt = (((1 - r²)^(1-s) - 1) / r^(2(1-s)) + 1) / (2(1-s))`,
and this value lies in `[0, 1/(2(1-s))]`; in particular it is `O(1)` as `r → 0`.
Credit: @yhay81

The integrand has an integrable singularity at `t = 1`; powers are real powers (`Real.rpow`).

Not stated here: the other items of the proposition and the asymptotic expansion itself.
-/

namespace OMA.S_arxiv_2001_09892

/-- Closed form and bounds for `∫₁^{1/r} t ((t² - 1)^(-s) - t^(-2s)) dt`. -/
theorem main : ∀ s r : ℝ, 0 < s → s < 1 → 0 < r → r < 1 →
    (∫ t in (1 : ℝ)..(1 / r), t * ((t ^ 2 - 1) ^ (-s) - t ^ (-2 * s))) =
      (((1 - r ^ 2) ^ (1 - s) - 1) / r ^ (2 * (1 - s)) + 1) / (2 * (1 - s)) ∧
    0 ≤ (((1 - r ^ 2) ^ (1 - s) - 1) / r ^ (2 * (1 - s)) + 1) / (2 * (1 - s)) ∧
    (((1 - r ^ 2) ^ (1 - s) - 1) / r ^ (2 * (1 - s)) + 1) / (2 * (1 - s)) ≤ 1 / (2 * (1 - s)) := by
  sorry

end OMA.S_arxiv_2001_09892
