import Mathlib.Data.Real.Basic

/-!
# The annulus thresholds 1/15 and 5/11 in the proof of Proposition thmanello

Source: https://arxiv.org/abs/2505.24387, proof of Proposition thmanello (Angela Pistoia,
Giuseppe Mario Rago and Giusi Vaira, "Multi-bubble solutions for the Brezis-Nirenberg
problem in four dimensions")
Credit: @yhay81

In the annulus `{ρ < |x| < 1}` the proof reduces the bounds `ρ₂ > 1/15` (case `k = 2`) and
`ρ₄ > 5/11` (case `k = 4`) to the sufficient condition
`(8ρ² - 16ρ²r² + 8r⁴) / (r⁴(1 - ρ²)) > c / r²` for all `r ∈ (ρ, 1)`, with `c = 1` and `c = 5`,
and states that this condition holds exactly for `ρ ∈ (1/15, 1)` and for `ρ ∈ (5/11, 1)`.
That elementary equivalence is stated here, for every real `ρ` with `0 < ρ < 1`.

Not stated: the PDE side of the proposition (the Green and Robin functions of the annulus,
the reduced energy `Λ₁`, the numbers `ρ_k` themselves), the paper's main theorem, and the
abstract's claims.
-/

namespace OMA.S_arxiv_2505_24387

/-- The sufficient condition of the proof with right-hand side `c / r²`. -/
def Cond (ρ c : ℝ) : Prop :=
  ∀ r : ℝ, ρ < r → r < 1 →
    c / r ^ 2 < (8 * ρ ^ 2 - 16 * ρ ^ 2 * r ^ 2 + 8 * r ^ 4) / (r ^ 4 * (1 - ρ ^ 2))

/-- For `0 < ρ < 1`: the condition with `c = 1` holds exactly when `ρ > 1/15`, and the one
with `c = 5` exactly when `ρ > 5/11`. -/
theorem main : ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
    (Cond ρ 1 ↔ 1 / 15 < ρ) ∧ (Cond ρ 5 ↔ 5 / 11 < ρ) := by
  sorry

end OMA.S_arxiv_2505_24387
