import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.NumberTheory.LSeries.Deriv

/-!
# What are necessary and/or sufficient conditions for a Dirichlet series to admit analytic continuation?

Source: https://mathoverflow.net/questions/476413

For every sequence bounded by one, we characterize meromorphic continuation from `Re(s) > 1`
to the whole complex plane. `LSeries` omits the coefficient at zero. The logarithmic moments
are the Taylor coefficients at `s = 2`, computed from the original sequence by weighting the
Dirichlet terms by powers of the logarithm and dividing by factorials.

The coefficient criterion asks for a polynomial with nonzero constant term for every integer
radius `R = 1, 2, …`. The convolution of its coefficients with the moments must be absolutely
summable with weights `R^k`. The polynomial may depend on `R`, allowing poles on arbitrarily
large disks. The convolution only uses `j ≤ k`, so each `k - j` is an ordinary nonnegative
difference.
-/

open scoped BigOperators

namespace OMA.S_mo_476413

/-- The log-weighted moment of order `k` at `2`. `LSeries.logMul` multiplies a sequence
pointwise by the logarithm of its index, and `^[k]` iterates that operation. -/
noncomputable def moment (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  ((-1 : ℂ) ^ k * LSeries (LSeries.logMul^[k] a) 2) / (k.factorial : ℂ)

/-- The `k`th coefficient after multiplying the moment series by a polynomial in `s - 2`. -/
noncomputable def weightedCoeff (a : ℕ → ℂ) (p : Polynomial ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1), p.coeff j * moment a (k - j)

/-- A criterion on the coefficient sequence for meromorphic continuation to all of `ℂ`. -/
theorem main :
    ∀ a : ℕ → ℂ, (∀ n ≥ 1, ‖a n‖ ≤ 1) →
      ((∃ F : ℂ → ℂ, Meromorphic F ∧ ∀ s : ℂ, 1 < s.re → F s = LSeries a s) ↔
        ∀ N : ℕ, ∃ p : Polynomial ℂ, p.coeff 0 ≠ 0 ∧
          Summable (fun k : ℕ ↦ ‖weightedCoeff a p k‖ * ((N : ℝ) + 1) ^ k)) := by sorry

end OMA.S_mo_476413
