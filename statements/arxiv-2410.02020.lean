import Mathlib

/-!
# Exact zero-energy power-law solutions `r(t) = (A t)^(J/(J+1))`

Source: arXiv:2410.02020 (Bizoń et al., multisoliton solutions for equivariant wave maps on a
`2+1` wormhole), Section 2 (the ODE approximation of the soliton chain): for `J ≥ 1` and
`A = (J+1)/√J`, the function `r(t) = (A t)^(J/(J+1))` solves `r'' = -r^(-(J+2)/J)` with zero
effective energy `r'² = J r^(-2/J)`; for `J = 1` this is the exact solution `r(t) = (2t)^(1/2)`
of `r'' = -1/r³` with `r'² - 1/r² = 0`.
Credit: @yhay81

Formal version: for every natural `J ≥ 1` there is a function `r'` such that for all `t > 0`,
`r` has derivative `r'(t)` at `t`, `r'` has derivative `-r(t)^(-(J+2)/J)` at `t`, and
`r'(t)² = J r(t)^(-2/J)` (real powers, `Real.rpow`).

Not stated here: the wave-map equation itself and the multisoliton construction.
-/

namespace OMA.S_arxiv_2410_02020

/-- `r(t) = ((J+1)/√J · t)^(J/(J+1))` satisfies `r'' = -r^(-(J+2)/J)` and `r'² = J r^(-2/J)`
on `t > 0`. -/
theorem main : ∀ J : ℕ, 1 ≤ J →
    ∃ r' : ℝ → ℝ, ∀ t : ℝ, 0 < t →
      HasDerivAt (fun t : ℝ => (((J : ℝ) + 1) / Real.sqrt J * t) ^ ((J : ℝ) / (J + 1)))
        (r' t) t ∧
      HasDerivAt r'
        (-((((J : ℝ) + 1) / Real.sqrt J * t) ^ ((J : ℝ) / (J + 1))) ^ (-((J : ℝ) + 2) / J)) t ∧
      r' t ^ 2 =
        J * ((((J : ℝ) + 1) / Real.sqrt J * t) ^ ((J : ℝ) / (J + 1))) ^ (-2 / (J : ℝ)) := by
  sorry

end OMA.S_arxiv_2410_02020
