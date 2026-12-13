import Mathlib

/-!
# Asymptotics of number of running maxima of iid random variables

Source: https://mathoverflow.net/questions/483468 (Nate River, 1 December 2024).
Credit: @Andyi955

Let `(X_i)_{i >= 1}` be a sequence of i.i.d. non-atomic real random variables (their CDF has no
jump discontinuities, i.e. `P(X_0 = x) = 0` for every `x : ℝ`). Given a realization `ω`, we say
that `X_i(ω)` is a running maximum if `X_i(ω) >= X_j(ω)` for all `j < i`. Let `M_n(ω)` denote the
number of running maxima among the first `n` variables.

The question asks whether `M_n ≍ log n` almost surely as `n -> ∞`, that is, whether there exist
deterministic constants `c, C > 0` such that for almost every `ω` there exists `N` (depending on
`ω`) with `c * log n <= M_n(ω) <= C * log n` for all `n >= N`.

Conventions:
* The sequence is indexed by `ℕ` (0-based), so the first `n` variables are `X 0, ..., X (n - 1)`,
  matching 1-based indexing `X_1, ..., X_n` up to index shift, and `runningMaxCount` counts indices
  `i ∈ Finset.range n` satisfying `∀ j < i, X j ω ≤ X i ω`.
* Non-atomicity of the common distribution (no jump discontinuities in the CDF) is expressed as
  `∀ x : ℝ, μ {ω | X 0 ω = x} = 0`.
-/

namespace OMA.S_mo_483468

open MeasureTheory ProbabilityTheory

/-- In a real sequence `x`, index `i` is a running maximum if `x j ≤ x i` for all `j < i`. -/
def isRunningMax (x : ℕ → ℝ) (i : ℕ) : Prop :=
  ∀ j < i, x j ≤ x i

/-- The number of running maxima among the first `n` entries `x 0, ..., x (n - 1)`. -/
noncomputable def runningMaxCount (x : ℕ → ℝ) (n : ℕ) : ℕ :=
  letI : DecidablePred (isRunningMax x) := Classical.decPred _
  ((Finset.range n).filter (isRunningMax x)).card

/-- **MathOverflow 483468.** For any i.i.d. sequence `(X_i)` of non-atomic real random variables,
there exist deterministic constants `c, C > 0` such that almost surely, for all sufficiently large
`n`, `c * Real.log n ≤ M_n ≤ C * Real.log n`. -/
theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ℕ → Ω → ℝ),
      (∀ i, Measurable (X i)) →
      iIndepFun X μ →
      (∀ i, IdentDistrib (X i) (X 0) μ μ) →
      (∀ x : ℝ, μ {ω | X 0 ω = x} = 0) →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
          c * Real.log (n : ℝ) ≤ (runningMaxCount (fun i => X i ω) n : ℝ) ∧
          (runningMaxCount (fun i => X i ω) n : ℝ) ≤ C * Real.log (n : ℝ) := by
  sorry

end OMA.S_mo_483468
