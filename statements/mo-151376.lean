import Mathlib

/-!
# Frobenius least squares and covariance likelihood can have different optimizers
Source: https://mathoverflow.net/questions/151376

The question asks whether minimizing the squared Frobenius distance to
the empirical covariance is equivalent to maximizing the displayed
likelihood in the given covariance family. The answer is no. Four
observations in dimension four and W = 0 suffice. The counterexample
has a global least-squares minimizer, and scaling its covariance gives
a larger likelihood. Taking the data matrix square makes both products
in the question well-typed. The answer on the page suggests
inequivalence without giving a counterexample.
-/

namespace OMA.S_mo_151376

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

noncomputable def covariance (W : Mat) (τ : Fin 4 → ℝ) (ρ σ : ℝ) : Mat :=
  (1 - ρ) • Matrix.diagonal (fun i ↦ (τ i) ^ 2) +
    ρ • Matrix.vecMulVec τ τ + σ ^ 2 • (W * W.transpose)

noncomputable def empirical (X : Mat) : Mat := (1 / 4 : ℝ) • (X * X.transpose)

noncomputable def loss (X A : Mat) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, (empirical X i j - A i j) ^ 2

noncomputable def logLikelihood (X A : Mat) : ℝ :=
  -4 * Real.log A.det - (X.transpose * A⁻¹ * X).trace

theorem main :
    ∃ (W X : Mat) (τ τ' : Fin 4 → ℝ) (ρ σ ρ' σ' : ℝ),
      (covariance W τ ρ σ).PosDef ∧ (covariance W τ' ρ' σ').PosDef ∧
      (∀ (u : Fin 4 → ℝ) (r s : ℝ), (covariance W u r s).PosDef →
        loss X (covariance W τ ρ σ) ≤ loss X (covariance W u r s)) ∧
      logLikelihood X (covariance W τ ρ σ) < logLikelihood X (covariance W τ' ρ' σ') := by
  sorry

end OMA.S_mo_151376
