import Mathlib

/-!
# MathOverflow 453275: estimating the means of several groups, pooling against separate estimation

Source: https://mathoverflow.net/questions/453275 (Kumar Kshitij Patel, 2023; the one answer only
points to the James-Stein estimator). In the rigorous version (Edit 1 of the question) there are
`M` Gaussian distributions `N(μ_m, σ² I_d)` with known `σ²`, a sample of size `N` from each, and
estimators `μ̂_1, …, μ̂_M` are judged by the average mean squared error

  AMSE = E[ (1/M) ∑_m ‖μ̂_m - μ_m‖² ],

the expectation being over the sampling of the data. The question computes two cases, the
separate sample means (`AMSE = σ² d / N`) and the single pooled mean of all `M N` observations
(`AMSE = σ² d / (M N) + ζ²`), and asks how small the AMSE can be made as a function of the
heterogeneity `ζ² = (1/M) ∑_m ‖μ_m - μ̄‖²`, where `μ̄` is the average of the `μ_m`: is there
something in between the two regimes, a trade-off like the one between bias and variance?

What is stated here. `main` answers this inside one explicit one-parameter family of estimators:
for a pooling weight `w`, group `m` is estimated by

  μ̂_m(w) = (1 - w) * (sample mean of group m) + w * (average of the M sample means).

With `V = d σ² / N` (the total sampling variance of one group's sample mean) and `c = 1 - 1/M`:

1. for every real `w`,  `AMSE(w) = V (1 - 2 c w + c w²) + w² ζ²`.
   `w = 0` gives `V` and `w = 1` gives `V/M + ζ²`, the two values computed in the question;
2. the weight `w* = c V / (c V + ζ²)` is optimal in the family: `AMSE(w*) ≤ AMSE(w)` for every
   real `w` (not only for `0 ≤ w ≤ 1`);
3. the optimal value is `AMSE(w*) = V - (c V)² / (c V + ζ²)`.

Status and scope, in plain words.
* This is a CLASSICAL textbook computation (shrinkage toward the grand mean, also called partial
  pooling; the same weight appears in the James-Stein / Efron-Morris estimators and in
  small-area estimation). It is not a new result and not an open problem.
* It does NOT give the smallest AMSE over all estimators, which is what the question ultimately
  asks for (a lower bound valid for every estimator, as a function of `ζ²`). It only settles the
  best mixture of the group's own mean with the pooled mean.
* The optimal weight `w*` depends on `ζ²`, which depends on the unknown means. So `μ̂(w*)` is an
  oracle benchmark, not an estimator that can be computed from the data alone; `main` says how
  good the family can be when the weight is tuned with knowledge of `ζ²`. (Estimating `w*` from
  the data is what the James-Stein type estimators do; that is not covered here.)
* The extra assumption `‖μ_m‖ = B` made at the end of the question is not used.

Encoding.
* The data are real random variables `X m i j` on a probability space `(Ω, P)`: group
  `m : Fin M`, observation `i : Fin N`, coordinate `j : Fin d`. `1 ≤ M` and `1 ≤ N` are assumed
  (with no group or no observation the averages below would be divisions by zero); `d = 0` and
  `M = 1` are allowed (for `M = 1`, `c = 0`, pooling changes nothing and `w* = 0`).
* Hypotheses on the data, weaker than in the question: for each coordinate `j` the `M N` real
  variables `X m i j` are mutually independent (`iIndepFun`), each `X m i j` is square
  integrable, has mean `μ m j` and variance `σ²`. No Gaussian assumption is made, and nothing
  is assumed about dependence between different coordinates of one observation. The samples of
  the question (independent vectors with law `N(μ_m, σ² I_d)`) satisfy all four hypotheses, so
  `main` applies to them; Gaussianity plays no role in this result.
* `sampleMean`, `grandMean`, `poolEst` are functions of the data `X` and of `ω` only, and `amse`
  is the Bochner integral over `Ω` of the average squared error of `poolEst`; the formula on the
  right-hand side of item 1 is not part of any definition. Under the hypotheses the integrand is
  integrable, so the integral is a genuine expectation.
* `zetaSq μ` is `ζ²`, `noiseVar d N σ` is `V`, `poolFrac M` is `c`, `optWeight` is `w*`.
* Degenerate case: if `c V + ζ² = 0` (which, all three terms being nonnegative, means `ζ² = 0`
  and `c V = 0`: one group only, or no noise, or `d = 0`, with all means equal), then `AMSE(w)`
  does not depend on `w`, every weight is optimal, and Lean's convention `x / 0 = 0` makes
  `optWeight = 0` and the right-hand side of item 3 equal to `V`. Items 2 and 3 are true as
  stated in that case too; no hypothesis excludes it.
* Real division by the natural numbers `M` and `N` uses the usual coercion to `ℝ`.

-- Credit: @Alegonca (agent: Claude Code)
-/

namespace OMA.S_mo_453275

open MeasureTheory ProbabilityTheory

/-- The sample mean of group `m`, coordinate `j`: `(1/N) ∑_i X m i j`. -/
noncomputable def sampleMean {Ω : Type} {M N d : ℕ} (X : Fin M → Fin N → Fin d → Ω → ℝ)
    (m : Fin M) (j : Fin d) (ω : Ω) : ℝ :=
  (∑ i : Fin N, X m i j ω) / N

/-- The average of the `M` sample means, coordinate `j` (the pooled mean of all `M N`
observations, since every group has `N` of them). -/
noncomputable def grandMean {Ω : Type} {M N d : ℕ} (X : Fin M → Fin N → Fin d → Ω → ℝ)
    (j : Fin d) (ω : Ω) : ℝ :=
  (∑ m : Fin M, sampleMean X m j ω) / M

/-- The pooling estimator of `μ m j` with weight `w`: own sample mean with weight `1 - w`,
pooled mean with weight `w`. -/
noncomputable def poolEst {Ω : Type} {M N d : ℕ} (w : ℝ) (X : Fin M → Fin N → Fin d → Ω → ℝ)
    (m : Fin M) (j : Fin d) (ω : Ω) : ℝ :=
  (1 - w) * sampleMean X m j ω + w * grandMean X j ω

/-- The average mean squared error of the pooling estimator with weight `w`:
`E[(1/M) ∑_m ‖μ̂_m(w) - μ_m‖²]`, the expectation taken over the data. -/
noncomputable def amse {Ω : Type} [MeasurableSpace Ω] {M N d : ℕ} (P : Measure Ω)
    (μ : Fin M → Fin d → ℝ) (X : Fin M → Fin N → Fin d → Ω → ℝ) (w : ℝ) : ℝ :=
  ∫ ω, (∑ m : Fin M, ∑ j : Fin d, (poolEst w X m j ω - μ m j) ^ 2) / M ∂P

/-- The heterogeneity `ζ² = (1/M) ∑_m ‖μ_m - μ̄‖²`, with `μ̄` the average of the `μ_m`. -/
noncomputable def zetaSq {M d : ℕ} (μ : Fin M → Fin d → ℝ) : ℝ :=
  (∑ m : Fin M, ∑ j : Fin d, (μ m j - (∑ k : Fin M, μ k j) / M) ^ 2) / M

/-- `V = d σ² / N`: the total variance of the sample mean of one group. -/
noncomputable def noiseVar (d N : ℕ) (σ : ℝ) : ℝ :=
  d * σ ^ 2 / N

/-- `c = 1 - 1/M`. -/
noncomputable def poolFrac (M : ℕ) : ℝ :=
  1 - 1 / (M : ℝ)

/-- The optimal pooling weight `w* = c V / (c V + ζ²)`. -/
noncomputable def optWeight {M d : ℕ} (N : ℕ) (σ : ℝ) (μ : Fin M → Fin d → ℝ) : ℝ :=
  poolFrac M * noiseVar d N σ / (poolFrac M * noiseVar d N σ + zetaSq μ)

theorem main : ∀ (M N d : ℕ), 1 ≤ M → 1 ≤ N → ∀ (σ : ℝ) (μ : Fin M → Fin d → ℝ)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin M → Fin N → Fin d → Ω → ℝ),
    (∀ j : Fin d, iIndepFun (fun t : Fin M × Fin N => X t.1 t.2 j) P) →
    (∀ m i j, MemLp (X m i j) 2 P) →
    (∀ m i j, ∫ ω, X m i j ω ∂P = μ m j) →
    (∀ m i j, variance (X m i j) P = σ ^ 2) →
    (∀ w : ℝ, amse P μ X w =
      noiseVar d N σ * (1 - 2 * poolFrac M * w + poolFrac M * w ^ 2) + w ^ 2 * zetaSq μ) ∧
    (∀ w : ℝ, amse P μ X (optWeight N σ μ) ≤ amse P μ X w) ∧
    amse P μ X (optWeight N σ μ) =
      noiseVar d N σ - (poolFrac M * noiseVar d N σ) ^ 2 /
        (poolFrac M * noiseVar d N σ + zetaSq μ) := by
  sorry

end OMA.S_mo_453275
