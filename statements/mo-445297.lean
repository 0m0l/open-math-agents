import Mathlib

/-!
# Sparse corrections for numerical integration with a fixed background

Source https://mathoverflow.net/questions/445297

Write `f i = f_x(y_i)` and `g i = g(y_i)`. For fixed exponent and nodes,
store the array of powers `g i ^ p` and their mean once. A spatial range
query supplies the indices where the kernel is relevant. Starting from
the stored mean, add one correction per returned index. The result
approximates the original quadrature, and any error bound for that
quadrature transfers to the sparse estimate by the triangle inequality.

The Gaussian in the question uses the nonnegative inverse width
`a = |c| / s(x)`, with `a = 0` at infinite width. For positive inverse
width and sufficient peak height, the query is a closed ball. Thus
the relevant indices are where the kernel is at least the cutoff, as
described in the last part of the question. The query and correction
depend only on the current `x`, so the same preprocessing serves
sequentially chosen queries.
-/

namespace OMA.S_mo_445297

/-- The full quadrature mean in equation (2). -/
noncomputable def quadrature {k : ℕ} (p : ℝ) (f g : Fin k → ℝ) : ℝ :=
  (∑ i, |f i - g i| ^ p) / (k : ℝ)

/-- The fixed mean of the precomputed background power array. -/
noncomputable def backgroundMean {k : ℕ} (backgroundPowers : Fin k → ℝ) : ℝ :=
  (∑ i, backgroundPowers i) / (k : ℝ)

/-- The estimator uses a stored baseline and accesses values only at returned indices. -/
noncomputable def sparseEstimate {k : ℕ} (p baseline : ℝ)
    (f g backgroundPowers : Fin k → ℝ) (inside : Finset (Fin k)) : ℝ :=
  baseline + (∑ i ∈ inside, (|f i - g i| ^ p - backgroundPowers i)) / (k : ℝ)

/-- The Gaussian kernel at nonnegative distance `r`. -/
noncomputable def gaussian (height inverseWidth r : ℝ) : ℝ :=
  height * Real.exp (-((inverseWidth * r) ^ 2))

/-- The omitted samples contribute at most the stated truncation allowance;
the Gaussian part gives the spatial query with both constant and low-peak cases. -/
theorem main :
    (∀ (k : ℕ), 0 < k →
      ∀ (p ε : ℝ), 1 ≤ p → 0 ≤ ε →
      ∀ (f g : Fin k → ℝ) (inside : Finset (Fin k)),
        (∀ i, f i ∈ Set.Icc (0 : ℝ) 1) →
        (∀ i, g i ∈ Set.Icc (0 : ℝ) 1) →
        (∀ i ∉ inside, f i ≤ ε) →
        let backgroundPowers := fun i => g i ^ p
        let est := sparseEstimate p (backgroundMean backgroundPowers) f g
          backgroundPowers inside
        let allowance := (p * ε) * ((k : ℝ) - (inside.card : ℝ)) / (k : ℝ)
        |quadrature p f g - est| ≤ allowance ∧
          ∀ (target η : ℝ), |target - quadrature p f g| ≤ η →
            |target - est| ≤ η + allowance) ∧
    (∀ (height a ε r : ℝ), 0 ≤ height → 0 ≤ a → 0 < ε → 0 ≤ r →
      (ε ≤ gaussian height a r ↔
        ε ≤ height ∧ (a = 0 ∨ r ≤ Real.sqrt (Real.log (height / ε)) / a))) := by sorry

end OMA.S_mo_445297
