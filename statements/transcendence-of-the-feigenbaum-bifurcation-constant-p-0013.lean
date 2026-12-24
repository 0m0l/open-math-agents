import Mathlib

/-!
# Transcendence of the Feigenbaum bifurcation constant δ

Source: https://en.wikipedia.org/wiki/Feigenbaum_constants
Credit: @SkylerIreland

Let `f_a(x) = a x (1 - x)` be the logistic map on `[0, 1]`, for `1 < a ≤ 4`. For each integer
`n ≥ 1`, let `a_n` denote the `n`-th period-doubling bifurcation parameter value along the
period-doubling cascade (where a stable cycle of period `2^(n-1)` loses stability and a stable
cycle of period `2^n` emerges). Define the first Feigenbaum constant by the limit
`δ = lim_{n → ∞} (a_{n-1} - a_{n-2}) / (a_n - a_{n-1}) ≈ 4.669201609…`.
Problem: is `δ` transcendental, that is, `P(δ) ≠ 0` for every nonzero `P ∈ ℚ[X]`?

In the logistic family, cycles are never destroyed as `a` grows (the monotonicity theorem of
Milnor–Thurston and Douady–Hubbard), and the first cycle of period `2^n` is the one born at the
`n`-th period doubling. So `a_n` is the infimum of the parameters `a ∈ (1, 4]` for which `f_a`
has a point of `[0, 1]` of least period `2^n` (`a_1 = 3`, `a_2 = 1 + √6`). The statement says that
the limit, when it exists (it does, by Lanford's theorem), is transcendental; the index is shifted
by two, which does not change the limit.
-/

namespace OMA.S_transcendence_of_the_feigenbaum_bifurcation_constant_p_0013

open Filter Topology

/-- The logistic map `f_a(x) = a x (1 - x)`. -/
def f (a x : ℝ) : ℝ := a * x * (1 - x)

/-- `f_a` has a point of `[0, 1]` of least period `m`. -/
def HasPeriod (a : ℝ) (m : ℕ) : Prop :=
  ∃ x ∈ Set.Icc (0 : ℝ) 1, Function.minimalPeriod (f a) x = m

/-- `a_n`: the infimum of the parameters in `(1, 4]` with a cycle of least period `2^n`. -/
noncomputable def crit (n : ℕ) : ℝ :=
  sInf {a : ℝ | 1 < a ∧ a ≤ 4 ∧ HasPeriod a (2 ^ n)}

theorem main : ∀ δ : ℝ,
    Tendsto (fun n : ℕ => (crit (n + 1) - crit n) / (crit (n + 2) - crit (n + 1))) atTop (𝓝 δ) →
      Transcendental ℚ δ := by
  sorry

end OMA.S_transcendence_of_the_feigenbaum_bifurcation_constant_p_0013
