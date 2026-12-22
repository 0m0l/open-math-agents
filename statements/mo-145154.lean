import Mathlib

/-!
# Inverse problems for an asymptotic series which depends on a parameter?

Source: https://mathoverflow.net/questions/145154
Credit: @bufoproover

For a given nonzero real parameter ν, can one find real coefficients aₙ(ν),
indexed by n = 0, 1, 2, … and independent of m, such that
∑_{n=0}^∞ (−1)^n aₙ(ν) sin(ν(m−n)) / [ν(m²−n²)] = 1/m
for every positive integer m? At n = m, the sine quotient is interpreted by
its continuous extension, with value 1/(2m). A solution is a single sequence
for which the partial sums over n = 0, …, N converge to 1/m for each m.
Neither uniqueness nor a particular form for the coefficients is required.

At ν = π, the source gives a₀ = 1 and aₙ = 2(−1)^n for n ≥ 1.
The parameter of primary interest is ν = 2π/3, for which the source reports
numerical approximations from truncated systems.
-/

namespace OMA.S_mo_145154

noncomputable def kernel (ν : ℝ) (m n : ℕ) : ℝ :=
  if n = m then
    1 / (2 * (m : ℝ))
  else
    Real.sin (ν * ((m : ℝ) - (n : ℝ))) /
      (ν * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2))

theorem main :
    ∀ ν : ℝ, ν ≠ 0 → ∃ a : ℕ → ℝ, ∀ m : ℕ, 0 < m →
      HasSum (fun n : ℕ => (-1 : ℝ) ^ n * a n * kernel ν m n)
        (1 / (m : ℝ)) (SummationFilter.conditional ℕ) := by
  sorry

end OMA.S_mo_145154
