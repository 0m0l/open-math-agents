import Mathlib

/-!
# A coefficient criterion for meromorphic continuation of a bounded Dirichlet series

Source: https://mathoverflow.net/questions/202399

The continuation is to the whole complex plane. At the centre 2, the
coefficients of the original Taylor expansion come from absolutely convergent
logarithmic moments of the input sequence. On each disk of radius `r`, one
tests whether multiplication by a finite product of linear factors gives
Taylor coefficients `bₙ` with bounded `‖bₙ‖ rⁿ`. The factors are allowed
to depend on the disk.
The continued function can be recovered disk by disk by summing these Taylor
series and dividing by the corresponding products, with removable values
filled in. The criterion uses convergence of coefficient sequences.
-/

open Function Set
open scoped ENNReal NNReal

noncomputable section

namespace OMA.S_mo_202399

def centre : ℂ := 2

def halfPlane : Set ℂ := {s | 1 < s.re}

/-- A polynomial in factored form when the multiplicities are nonnegative
and finitely supported. -/
def multiplier (d : ℂ → ℤ) : ℂ → ℂ :=
  ∏ᶠ a, (fun s : ℂ ↦ s - a) ^ d a

/-- The unnormalised logarithmic moment, including the differentiation sign. -/
def moment (x : ℕ → ℂ) (n : ℕ) : ℂ :=
  (-1) ^ n * LSeries (LSeries.logMul^[n] x) centre

/-- The coefficients of the product with the multiplier are given by Leibniz's rule. -/
def productCoefficient (x : ℕ → ℂ) (d : ℂ → ℤ) (n : ℕ) : ℂ :=
  (∑ j ∈ Finset.range (n + 1),
    (n.choose j : ℂ) * iteratedDeriv j (multiplier d) centre * moment x (n - j)) /
    (n.factorial : ℂ)

def productSeries (x : ℕ → ℂ) (d : ℂ → ℤ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (productCoefficient x d)

/-- A bounded Dirichlet series extends meromorphically to the plane exactly when the
coefficient-radius test succeeds on every finite disk about 2. Mathlib's L-series
omits the term at index zero. -/
theorem main :
    ∀ x : ℕ → ℂ, (∃ M : ℝ, ∀ n ≠ 0, ‖x n‖ ≤ M) →
      ((∃ F : ℂ → ℂ, Meromorphic F ∧ EqOn F (LSeries x) halfPlane) ↔
        ∀ r : ℝ≥0, 0 < r → ∃ d : ℂ → ℤ, d.HasFiniteSupport ∧
          (∀ a, 0 ≤ d a) ∧ d centre = 0 ∧
          ∃ C : ℝ, ∀ n, ‖productCoefficient x d n‖ * (r : ℝ) ^ n ≤ C) := by
  sorry

end OMA.S_mo_202399
