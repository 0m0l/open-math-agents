import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Finset.Max
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spacing of zeros of the zeta function on the critical line

Source: https://mathoverflow.net/questions/37446
Question by Tom Dickens (CC BY-SA).
Credit: @yuanli19960805

Saker, arXiv:0906.5458, defines a single limsup Λ in (1.4). The order k
enters the mixed moments in (1.13) and labels the lower bounds in (1.18).
Here is an explicit family of bounds illustrating that distinction. The
endpoint estimate is elementary, with no reliance on any conjectured values
of moment constants or the numerical entries in the table.

The proof allows the critical-line function itself and any C¹ phase choice
with the same modulus, in particular the Hardy Z convention.
-/

namespace OMA.S_mo_37446

open MeasureTheory Filter
open scoped ENNReal
noncomputable section

def critical (t : ℝ) : ℂ := riemannZeta (1 / 2 + (t : ℂ) * Complex.I)

/-- A tail of the distinct ordinates of the critical-line zeros, above 1. -/
def consecutive (γ : ℕ → ℝ) : Prop :=
  StrictMono γ ∧ (∀ n, 1 < γ n) ∧ Tendsto γ atTop atTop ∧
    (∀ n, critical (γ n) = 0) ∧
    ∀ n t, γ n < t → t < γ (n + 1) → critical t ≠ 0

/-- The spacing normalized by the mean gap scale 2π / log t. -/
def spacing (γ : ℕ → ℝ) (n : ℕ) : ℝ :=
  (γ (n + 1) - γ n) * Real.log (γ n) / (2 * Real.pi)

/-- The limsup in equation (1.4), independent of a moment parameter. -/
def gapLimsup (γ : ℕ → ℝ) : ℝ≥0∞ :=
  limsup (fun n => ENNReal.ofReal (spacing γ n)) atTop

def mass (f : ℝ → ℂ) (k : ℕ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ‖f t‖ ^ (2 * k)

def energy (f : ℝ → ℂ) (k : ℕ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, (k : ℝ) ^ 2 * ‖f t‖ ^ (2 * (k - 1)) * ‖deriv f t‖ ^ 2

/-- An explicit lower bound on the largest normalized gap in a finite block.
The quotient is zero when the denominator vanishes. -/
def blockBound (γ : ℕ → ℝ) (f : ℝ → ℂ) (k i j : ℕ) : ℝ :=
  Real.sqrt (4 * mass f k (γ i) (γ j) / energy f k (γ i) (γ j)) *
    Real.log (γ i) / (2 * Real.pi)

/-- For a fixed moment order, take all blocks starting at i, then the limsup. -/
def orderBound (γ : ℕ → ℝ) (f : ℝ → ℂ) (k : ℕ) : ℝ≥0∞ :=
  limsup (fun i => ⨆ j, ⨆ (_ : i < j), ENNReal.ofReal (blockBound γ f k i j)) atTop

/-- Mixed moment data on any sequence of increasingly late blocks. The
logarithmic factor accounts for the extra two powers in the derivative
moment. The same positive weight normalizes both integrals. -/
def momentLimits (γ : ℕ → ℝ) (f : ℝ → ℂ) (k : ℕ) (a b : ℝ) : Prop :=
  ∃ i j : ℕ → ℕ, ∃ w : ℕ → ℝ,
    Tendsto i atTop atTop ∧ (∀ n, i n < j n ∧ 0 < w n) ∧
    Tendsto (fun n => w n * ((Real.log (γ (i n))) ^ 2 *
      mass f k (γ (i n)) (γ (j n)))) atTop (nhds a) ∧
    Tendsto (fun n => w n * energy f k (γ (i n)) (γ (j n))) atTop (nhds b)

theorem main :
    ContDiff ℝ 1 critical ∧
    ∀ γ : ℕ → ℝ, consecutive γ →
    ∀ f : ℝ → ℂ, ContDiff ℝ 1 f → (∀ t, ‖f t‖ = ‖critical t‖) →
      (∀ k : ℕ, 0 < k →
        (∀ i j, i < j → ∃ n, i ≤ n ∧ n < j ∧ blockBound γ f k i j ≤ spacing γ n) ∧
        (∀ c : ℝ, (∀ m : ℕ, ∃ i j : ℕ, m ≤ i ∧ i < j ∧ c < blockBound γ f k i j) →
          (∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ c < spacing γ n) ∧
            ENNReal.ofReal c ≤ gapLimsup γ) ∧
        (∀ a b : ℝ, 0 < b → momentLimits γ f k a b →
          ENNReal.ofReal (Real.sqrt (4 * a / b) / (2 * Real.pi)) ≤ orderBound γ f k) ∧
        orderBound γ f k ≤ gapLimsup γ) ∧
      (⨆ k : ℕ, orderBound γ f (k + 1)) ≤ gapLimsup γ := by
  sorry

end

end OMA.S_mo_37446
