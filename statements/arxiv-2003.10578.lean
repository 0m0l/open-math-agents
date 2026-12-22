import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The two expressions for the conjectured critical exponent `p_μ(n)` agree

Source: https://arxiv.org/abs/2003.10578, equation `(eq:pmu)` in Section 1, subsection
"Scale-invariant damped wave equation" (Ning-An Lai, Nico Michele Schiavone, Hiroyuki Takamura,
"Heat-like and wave-like lifespan estimates for solutions of semilinear damped wave equations
via a Kato's type lemma").

The paper defines the Fujita and Strauss exponents `p_F(ν) = 1 + 2/ν` for `ν > 0` and
`p_S(ν) = (ν + 1 + √(ν² + 10ν − 7)) / (2(ν − 1))` for `ν > 1` (both `+∞` otherwise),
`μ_*(n) = (n² + n + 2)/(n + 2)` and `[x]₋ = (|x| − x)/2 = max(−x, 0)`, and asserts in
`(eq:pmu)` that for `μ ≥ 0`
`max{p_F(n − [μ − 1]₋), p_S(n + μ)} = p_S(n + μ)` if `0 ≤ μ < μ_*`, and `= p_F(n)` if `μ ≥ μ_*`.

Stated here for every integer `n ≥ 1` and real `μ ≥ 0` with `n + μ > 1`: then
`n − [μ − 1]₋ > 0` and `n + μ > 1`, so all exponents involved are finite and given by the
formulas above (the excluded case `n = 1`, `μ = 0` has both sides `+∞`). `pF` and `pS` below
are those formulas.

Credit: @yhay81

Not stated here: the paper's conjecture that `p_μ(n)` is the critical exponent of the
scale-invariant damped wave equation, and its lifespan estimates.
-/

namespace OMA.S_arxiv_2003_10578

/-- The Fujita exponent `p_F(ν) = 1 + 2/ν` (the paper's value for `ν > 0`). -/
noncomputable def pF (ν : ℝ) : ℝ := 1 + 2 / ν

/-- The Strauss exponent `p_S(ν) = (ν + 1 + √(ν² + 10ν − 7)) / (2(ν − 1))` (the paper's value
for `ν > 1`). -/
noncomputable def pS (ν : ℝ) : ℝ := (ν + 1 + Real.sqrt (ν ^ 2 + 10 * ν - 7)) / (2 * (ν - 1))

theorem main : ∀ (n : ℕ) (μ : ℝ), 1 ≤ n → 0 ≤ μ → 1 < (n : ℝ) + μ →
    max (pF (n - max (-(μ - 1)) 0)) (pS (n + μ)) =
      if μ < ((n : ℝ) ^ 2 + n + 2) / (n + 2) then pS (n + μ) else pF n := by
  sorry

end OMA.S_arxiv_2003_10578
