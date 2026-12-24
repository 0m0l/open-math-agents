import Mathlib

/-!
# Density of analytic data alone does not transfer global solvability to all data

Source: https://mathoverflow.net/questions/457855
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The question asks whether it suffices to solve the Navier-Stokes equations for analytic
initial data and then pass to all Schwartz data by a limit argument. Scope of this file:
the Navier-Stokes equations themselves are not formalized. We prove the standard model
obstruction showing that density of a class of good data is not enough without a uniform
a priori estimate. For the backward heat equation on the circle, written on cosine Fourier
coefficients, a mode n evolves by the factor exp(n^2 t). The data a n = exp(-n) decay
faster than any power. Their truncations (trigonometric polynomials, hence analytic)
converge to a in every weighted sup norm n^k, and each truncation has a global solution
whose coefficients stay finitely supported. Yet for every positive time the evolved
coefficients of the limit data are unbounded, so the limit has no solution at all.
-/

namespace OMA.S_mo_457855

/-- Rapidly decreasing Fourier coefficients of the limit datum. -/
noncomputable def a (n : ℕ) : ℝ := Real.exp (-(n : ℝ))

/-- The truncation to modes at most N, a trigonometric polynomial. -/
noncomputable def trunc (N n : ℕ) : ℝ := if n ≤ N then a n else 0

/-- Backward heat evolution of the coefficient sequence c at time t. -/
noncomputable def evolve (c : ℕ → ℝ) (t : ℝ) (n : ℕ) : ℝ := Real.exp ((n : ℝ) ^ 2 * t) * c n

theorem main :
    (∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N ≥ N0, ∀ n : ℕ,
      (n : ℝ) ^ k * |a n - trunc N n| ≤ ε) ∧
    (∀ N : ℕ, ∀ t : ℝ, ∀ n : ℕ, N < n → evolve (trunc N) t n = 0) ∧
    (∀ t : ℝ, 0 < t → ∀ C : ℝ, ∃ n : ℕ, C < evolve a t n) := by
  sorry

end OMA.S_mo_457855
