import Mathlib

/-!
# Which dimensions n make the correlation map c_n surjective for the Rademacher law?
Source: https://mathoverflow.net/questions/383125

For a law `lam` on the reals with finite second moment, `P_{n,lam}` is the set of probability
measures on `R^n` all of whose one-dimensional marginals equal `lam`, and `c_n` sends such a measure
to its correlation matrix. The asker wants to know, for a given `lam`, the integers `n` for which
`c_n` is surjective onto the set of correlation matrices (symmetric positive semidefinite, unit
diagonal), and which non-Gaussian `lam` can make `c_n` surjective for every `n`.

Claim for the symmetric Bernoulli (Rademacher) law `lam = (delta_1 + delta_{-1}) / 2`:
`c_n` is surjective exactly when `n <= 2`. In particular it is not surjective for any `n >= 3`
(the correlation matrix with all three off-diagonal entries of a triple equal to `-1/2` would force
the sum of three Rademacher coordinates to vanish, impossible for a sum of three odd integers),
so the Rademacher law is not a non-Gaussian example of the kind the asker looks for.
The correlation matrix is the usual `cov(x_i, x_j) / sqrt(var x_i * var x_j)`.
-/

open MeasureTheory

namespace OMA.S_mo_383125

/-- The Rademacher law `(delta_1 + delta_{-1}) / 2` on the reals. -/
noncomputable def rad : Measure ℝ := (2⁻¹ : ENNReal) • (Measure.dirac 1 + Measure.dirac (-1))

/-- `P_{n,lam}`: probability measures on `R^n` with every coordinate marginal equal to `lam`. -/
def Pn (n : ℕ) (lam : Measure ℝ) : Set (Measure (Fin n → ℝ)) :=
  {μ | IsProbabilityMeasure μ ∧ ∀ i, μ.map (fun x => x i) = lam}

/-- The correlation matrix of a measure on `R^n`. -/
noncomputable def corr {n : ℕ} (μ : Measure (Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  (∫ x, x i * x j ∂μ - (∫ x, x i ∂μ) * ∫ x, x j ∂μ) /
    Real.sqrt ((∫ x, x i ^ 2 ∂μ - (∫ x, x i ∂μ) ^ 2) * (∫ x, x j ^ 2 ∂μ - (∫ x, x j ∂μ) ^ 2))

/-- Correlation matrices: symmetric positive semidefinite with unit diagonal. -/
def IsCorrMatrix {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  R.PosSemidef ∧ ∀ i, R i i = 1

theorem main : ∀ n : ℕ, 0 < n →
    ((∀ R : Matrix (Fin n) (Fin n) ℝ, IsCorrMatrix R → ∃ μ ∈ Pn n rad, corr μ = R) ↔ n ≤ 2) := by
  sorry

end OMA.S_mo_383125
