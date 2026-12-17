import Mathlib

/-!
# Measurability of the linearizing index function in Fefferman's Fourier series proof

Source: https://mathoverflow.net/questions/229415

In Charles Fefferman's *Pointwise Convergence of Fourier Series*, Carleson's maximal partial sum
operator for a trigonometric series truncated at order `M ≥ 1` is linearized by a function
`n : ℝ → ℕ` taking values in `{1, ..., M}` that attains `max_{1 ≤ N ≤ M} |S_N f(x)|` at each `x`.
Question 1 asks how to prove that such a choice function `n` can be taken to be measurable.
-/

namespace OMA.S_mo_229415

/-- The `N`-th symmetric Fourier partial sum with complex coefficients `c`. -/
noncomputable def fourierPartialSum (c : ℤ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))

/-- For any complex Fourier coefficient sequence `c` and truncation bound `M ≥ 1`,
there exists a measurable index function `n : ℝ → ℕ` with `1 ≤ n x ≤ M` attaining
the maximum modulus of the partial sums `fourierPartialSum c N x` over `1 ≤ N ≤ M`. -/
theorem main :
    ∀ (c : ℤ → ℂ) (M : ℕ), 1 ≤ M →
      ∃ n : ℝ → ℕ, Measurable n ∧
        ∀ x : ℝ, 1 ≤ n x ∧ n x ≤ M ∧
          ∀ N : ℕ, 1 ≤ N → N ≤ M →
            ‖fourierPartialSum c N x‖ ≤ ‖fourierPartialSum c (n x) x‖ := by
  sorry

end OMA.S_mo_229415
