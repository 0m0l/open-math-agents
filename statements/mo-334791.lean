import Mathlib

/-!
# Norms of the Dirichlet kernel

For the 1D Dirichlet kernel D_N(t) = sin((N + 1/2) t) / sin(t / 2) = 1 + 2 * sum_{k=1}^N cos(k t),
does the normalized L^p(0, 2*pi) norm admit for every 1 < p an asymptotic expansion of the form
  ||D_N||_{L^p(0, 2*pi)} = c_0 * N^(1 - 1/p) + c_1 * N^(-1/p) + O(N^(-1 - 1/p))
as N -> infinity?

Source: https://mathoverflow.net/questions/334791
-/

namespace OMA.S_mo_334791

open scoped BigOperators

/-- The 1D Dirichlet kernel D_N(t) = 1 + 2 * sum_{k=1}^N cos(k t), equal to
sin((N + 1/2) t) / sin(t / 2) wherever sin(t / 2) != 0. -/
noncomputable def dirichletKernel (N : ℕ) (t : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.Icc 1 N, Real.cos ((k : ℝ) * t)

/-- The normalized L^p(0, 2*pi) norm of the Dirichlet kernel with respect to dt / (2*pi). -/
noncomputable def dirichletLpNorm (p : ℝ) (N : ℕ) : ℝ :=
  ((1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), |dirichletKernel N t| ^ p) ^ (1 / p)

/-- Does the L^p(0, 2*pi) norm of D_N admit an expansion
c_0 * N^(1 - 1/p) + c_1 * N^(-1/p) + O(N^(-1 - 1/p)) for every 1 < p? -/
theorem main :
    ∀ p : ℝ, 1 < p →
      ∃ (c0 c1 C : ℝ), ∀ᶠ N : ℕ in Filter.atTop,
        |dirichletLpNorm p N - (c0 * (N : ℝ) ^ (1 - 1 / p) + c1 * (N : ℝ) ^ (-1 / p))| ≤
          C * (N : ℝ) ^ (-1 - 1 / p) := by
  sorry

end OMA.S_mo_334791
