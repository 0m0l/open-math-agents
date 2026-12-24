import Mathlib

/-!
# Squares are Λ(p) for p < 4 (Rudin)

Source: https://zbmath.org/?q=an:1016.43004
Credit: @SkylerIreland

For an integer `N ≥ 1`, coefficients `a = (a_1, …, a_N) ∈ ℂ^N` and `t ∈ [0, 1]`, put
`F_{N,a}(t) = ∑_{n=1}^N a_n e^{2πi n² t}`, and let `‖F‖_{L^p(T)} = (∫_0^1 |F(t)|^p dt)^{1/p}` in the
normalized measure of the period. Is it true that for every real `p` with `2 < p < 4` there is a
constant `C_p > 0`, independent of `N` and `a`, such that for every `N ≥ 1` and every `a ∈ ℂ^N`,
`‖F_{N,a}‖_{L^p(T)} ≤ C_p (∑_{n=1}^N |a_n|²)^{1/2}`? Equivalently, is the set of squares a
`Λ(p)` set for every `2 < p < 4`?

The coefficients are the values `a 1, …, a N` of a function `a : ℕ → ℂ`.
-/

namespace OMA.S_squares_are_p_for_p_4_rudin_p_0098

/-- `F N a t = ∑_{n=1}^N a_n e^{2πi n² t}`. -/
noncomputable def F (N : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n * Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) ^ 2 * (t : ℂ)))

theorem main : ∀ p : ℝ, 2 < p → p < 4 → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ a : ℕ → ℂ,
    (∫ t in (0 : ℝ)..1, ‖F N a t‖ ^ p) ^ (1 / p) ≤
      C * Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) := by
  sorry

end OMA.S_squares_are_p_for_p_4_rudin_p_0098
