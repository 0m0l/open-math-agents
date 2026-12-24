import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.Deriv

/-!
# A Taylor radius criterion for meromorphic Euler products

Source: reuns, https://mathoverflow.net/questions/246977
Credit: @siddsg7

This answers the characterization question for bounded complex sequences.
The right side uses only a germ at 2 calculated from the input sequence.
On Re s > 1 set G(s) = exp(-∑ a(n) Λ(n) / (log n · n^s)), with terms at
zero and one set to zero. This uses a(p^k)/k at each prime power. For each
R > 0 some finite product Q of shifted powers must give Q·G Taylor radius
at least R at 2. Different radii may use unrelated multipliers.
Equivalently one tests the Taylor coefficients after finite convolution
with the coefficients of a monic polynomial. No information
about the continuation, or any prescribed system of poles, is required.
The criterion is analytic and need not be a terminating algorithm. It does
not assume the Riemann hypothesis or classify products by automorphic origin.

The von Mangoldt function puts log p at each positive power of p and zero
elsewhere. The logarithmic derivative equation includes actual convergence.
Boundedness is expressed as a uniform norm bound. On Re s > 1 the
logarithmic derivative is taken in the usual pointwise sense, so the
function is holomorphic and nonvanishing there.
-/

namespace OMA.S_mo_246977
open Filter Metric Set
open scoped Topology NNReal ENNReal
noncomputable section

def RightEquation (a : ℕ → ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 1 < s.re → AnalyticAt ℂ f s ∧ f s ≠ 0 ∧
    HasSum (fun n : ℕ => a n * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s)
      (deriv f s / f s)

def multiplier (t : Finset ℂ) (n : ℂ → ℕ) (s : ℂ) : ℂ :=
  ∏ u ∈ t, (s - u) ^ n u

def RadiusTest (f : ℂ → ℂ) : Prop :=
  ∀ R : ℝ≥0, 0 < R → ∃ (t : Finset ℂ) (n : ℂ → ℕ) (p : FormalMultilinearSeries ℂ ℂ ℂ),
    HasFPowerSeriesAt (multiplier t n * f) p 2 ∧ (R : ℝ≥0∞) ≤ p.radius

def coeff (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  a n * ((ArithmeticFunction.vonMangoldt n / Real.log n : ℝ) : ℂ)

def euler (a : ℕ → ℂ) (s : ℂ) : ℂ := Complex.exp (-LSeries (coeff a) s)

def Claim : Prop :=
  ∀ a : ℕ → ℂ, (∃ C : ℝ, ∀ n, ‖a n‖ ≤ C) →
    ((∃ f : ℂ → ℂ, RightEquation a f ∧ ∀ z, MeromorphicAt f z) ↔ RadiusTest (euler a))

theorem main : Claim := by
  sorry
end
end OMA.S_mo_246977
