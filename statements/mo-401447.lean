import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
Source: https://mathoverflow.net/questions/401447

The prime-side input is the logarithmic expansion in the paper cited by the
question, instantiated with the nontrivial zeros of Riemann zeta counted with
multiplicity. The three comparisons follow by translating it from zero to
one and using reflection about one half. The integer-side expansion instead
comes from Euler's sine product. Its reflection is about zero.

The two definitions of the integer coefficients in the question agree at
every degree above one. At degree one the paired sum is zero and the special
value is minus one half. Multiplying the even factor by exp(x / 2) accounts
for that difference. In the last displayed comparison the Stirling formula
is for positive j. At j = 0 its value needs an additional one to agree
with the preceding comparison.
-/

open scoped ENNReal

namespace OMA.S_mo_401447

/-- Twice Riemann's entire xi function. -/
noncomputable def primeXi (z : ℂ) : ℂ :=
  1 + z * (z - 1) * completedRiemannZeta₀ z

/-- The logarithm of twice Riemann's xi function along the real axis. -/
noncomputable def primeLog (x : ℝ) : ℝ := Real.log (primeXi x).re

/-- An enumeration of the upper-half-plane zeta zeros, counted with their analytic orders. -/
structure PrimeZeros where
  zero : ℕ → ℂ
  isZero : ∀ n, 0 < (zero n).im ∧ riemannZeta (zero n) = 0
  multiplicity : ∀ z : ℂ, 0 < z.im →
    {n : ℕ | zero n = z}.Finite ∧
      {n : ℕ | zero n = z}.ncard = (analyticOrderAt riemannZeta z).toNat

/-- The power sum over conjugate pairs of nontrivial zeta zeros. -/
noncomputable def primePower (ρ : PrimeZeros) (k : ℕ) : ℝ :=
  ∑' n : ℕ, ((ρ.zero n)⁻¹ ^ k + (star (ρ.zero n))⁻¹ ^ k).re

/-- The positive heights of the integer-counting zeros. -/
noncomputable def integerHeight (n : ℕ) : ℝ := 2 * Real.pi * (n + 1)

/-- The positive imaginary integer-counting zeros. -/
noncomputable def integerZero (n : ℕ) : ℂ := (integerHeight n : ℂ) * Complex.I

/-- The paired power sum over the integer-counting zeros. -/
noncomputable def integerPower (k : ℕ) : ℂ :=
  ∑' n : ℕ, ((integerZero n)⁻¹ ^ k + (-integerZero n)⁻¹ ^ k)

/-- The real coefficients of the even logarithm. -/
noncomputable def integerCoeff (k : ℕ) : ℝ := (integerPower k).re

/-- The zeta-value normalization appearing in the question. -/
noncomputable def specialValue (k : ℕ) : ℂ :=
  riemannZeta (1 - (k : ℂ)) / Complex.Gamma k

/-- The real coefficients of the normalized logarithm. -/
noncomputable def normalizedCoeff (k : ℕ) : ℝ := (specialValue k).re

/-- The logarithm of the even integer factor, with its removable value at zero. -/
noncomputable def integerLog (x : ℝ) : ℝ :=
  Real.log (if x = 0 then 1 else 2 * Real.sinh (x / 2) / x)

/-- The even logarithm with its linear term adjusted to match the zeta values. -/
noncomputable def normalizedLog (x : ℝ) : ℝ := integerLog x + x / 2

/-- The derivative of the normalized logarithm near one. -/
noncomputable def normalizedSlope (x : ℝ) : ℝ :=
  1 + 1 / (Real.exp x - 1) - 1 / x

/-- The power series of a logarithm with the indicated negative power-sum coefficients. -/
noncomputable def logSeries (a : ℕ → ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ (fun k ↦ -a k / k)

/-- The zeroth-order comparison at one, with indexing starting at one. -/
noncomputable def valueSum (a : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, a (k + 1) / (k + 1 : ℕ)

/-- The binomial-weighted comparison for the derivative of the logarithm. -/
noncomputable def binomialSum (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑' l : ℕ, ((j + l).choose j : ℝ) * a (j + l + 1)

/-- The translated integer coefficient, in the Stirling-number form of the question. -/
noncomputable def stirlingValue (j : ℕ) : ℝ :=
  -1 + (∑ l ∈ Finset.range (j + 1),
      (l.factorial : ℝ) * (Nat.stirlingSecond (j + 1) (l + 1) : ℝ) *
        (1 / (Real.exp 1 - 1)) ^ (l + 1)) / (j.factorial : ℝ)

theorem main :
    ∀ (ρ : PrimeZeros) (r : ℝ≥0∞), 1 < r →
      HasFPowerSeriesOnBall primeLog (logSeries (primePower ρ)) 0 r →
      (∀ x, primeLog (1 - x) = primeLog x) ∧
      (∀ x, integerLog (-x) = integerLog x) ∧
      HasFPowerSeriesOnBall integerLog (logSeries integerCoeff) 0 2 ∧
      HasFPowerSeriesOnBall normalizedLog (logSeries normalizedCoeff) 0 2 ∧
      (valueSum (primePower ρ) = 0 ∧ primePower ρ 1 = -binomialSum (primePower ρ) 0 ∧
        ∀ j, primePower ρ (j + 1) = (-1 : ℝ) ^ (j + 1) * binomialSum (primePower ρ) j) ∧
      ((∀ k, Odd k → integerPower k = 0) ∧ specialValue 1 = -1 / 2 ∧
        ∀ j, specialValue (j + 2) = integerPower (j + 2)) ∧
      (valueSum normalizedCoeff = -Real.log (Real.exp 1 - 1) ∧
        -binomialSum normalizedCoeff 0 = 1 / (Real.exp 1 - 1) ∧
        ∀ j, (-1 : ℝ) ^ (j + 1) * binomialSum normalizedCoeff j =
          stirlingValue j + if j = 0 then 1 else 0) ∧
      (valueSum integerCoeff = 1 / 2 - Real.log (Real.exp 1 - 1) ∧
        ∀ j, binomialSum integerCoeff j =
          binomialSum normalizedCoeff j + if j = 0 then 1 / 2 else 0) := by
  sorry

end OMA.S_mo_401447
