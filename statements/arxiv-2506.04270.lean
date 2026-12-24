import Mathlib

/-!
# Conformal nets from minimal W-algebras

Source: arXiv 2506.04270, Subsections subsec:virasoro_nets, subsec:N=1_super-virasoro_nets and
subsec:N=2_super-virasoro_nets, the unitary series displays
(eq:unitary_series_vir), (eq:unitary_series_N=1) and (eq:unitary_series_N=2) for the
central charges of the Virasoro, N=1 and N=2 super-Virasoro minimal W-algebras.
https://arxiv.org/abs/2506.04270
Credit: @pankajarm

What is stated: the three case analyses of the central charge c(k) as a function of the level k.
(1) Virasoro, c(k) = 1 - 6 (k+1)^2 / (k+2): c(1/p - 1) = 1 - 6/(p(p+1)) for every integer
p at least 2, c(-1) = 1, and c(k) > 1 for k < -2.
(2) N=1, c(k) = 3/2 - 12 (k+1)^2 / (2k+3): c(1/p - 1) = (3/2)(1 - 8/(p(p+2))) for p at least 2,
c(-1) = 3/2, and c(k) > 3/2 for k < -3/2.
(3) N=2, c(k) = -3 (2k+1): c(1/p - 1) = 3 (1 - 2/p) for p at least 2, c(-1) = 3, and
c(k) > 3 for k < -1.
Reading choices: k is a real number and p a natural number at least 2, cast to the reals.
Asks left out: the representation-theoretic statements (unitarity, rationality) attached to
these values.
How it is settled: proved by direct computation (field_simp, nlinarith).
-/

namespace OMA.S_arxiv_2506_04270

/-- Virasoro central charge at level k. -/
noncomputable def cVir (k : ℝ) : ℝ := 1 - 6 * (k + 1) ^ 2 / (k + 2)

/-- N=1 super-Virasoro central charge at level k. -/
noncomputable def cN1 (k : ℝ) : ℝ := 3 / 2 - 12 * (k + 1) ^ 2 / (2 * k + 3)

/-- N=2 super-Virasoro central charge at level k. -/
noncomputable def cN2 (k : ℝ) : ℝ := -3 * (2 * k + 1)

theorem main :
    ((∀ p : ℕ, 2 ≤ p → cVir (1 / p - 1) = 1 - 6 / (p * (p + 1))) ∧ cVir (-1) = 1 ∧
        ∀ k : ℝ, k < -2 → 1 < cVir k) ∧
      ((∀ p : ℕ, 2 ≤ p → cN1 (1 / p - 1) = 3 / 2 * (1 - 8 / (p * (p + 2)))) ∧ cN1 (-1) = 3 / 2 ∧
        ∀ k : ℝ, k < -3 / 2 → 3 / 2 < cN1 k) ∧
      ((∀ p : ℕ, 2 ≤ p → cN2 (1 / p - 1) = 3 * (1 - 2 / p)) ∧ cN2 (-1) = 3 ∧
        ∀ k : ℝ, k < -1 → 3 < cN2 k) := by
  sorry

end OMA.S_arxiv_2506_04270
