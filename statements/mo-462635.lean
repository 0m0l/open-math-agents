import Mathlib

/-! One-dimensional golf with Gaussian error proportional to stroke size.
Source: https://mathoverflow.net/questions/462635
Credit: @seionwon -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace OMA.S_mo_462635

abbrev Stroke := Set.Icc (0:ℝ) 1
def normal : Measure ℝ := gaussianReal 0 1

def nextRadius (c r : ℝ) (t : Stroke) (z : ℝ) :=
  r * |1-(t:ℝ)+(t:ℝ)*Real.sqrt c*z|

def cost (c : ℝ) (f : ℝ → ℝ≥0∞) (r : ℝ) (t : Stroke) : ℝ≥0∞ :=
  ∫⁻ z, f (nextRadius c r t z) ∂normal

def compactStep (c : ℝ) (f : ℝ → ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
  if 1 < r then 1 + ⨅ t : Stroke, cost c f r t else 0

def horizon (c : ℝ) : ℕ → ℝ → ℝ≥0∞
  | 0 => fun _ => 0
  | n+1 => compactStep c (horizon c n)

def radialValue (c r : ℝ) : ℝ≥0∞ := ⨆ n : ℕ, horizon c n r
def value (c x : ℝ) : ℝ≥0∞ := radialValue c |x|

/-- A signed stroke with mean μ and variance c μ², from a signed position x. -/
def strokeCost (c : ℝ) (f : ℝ → ℝ≥0∞) (x μ : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, f (x+μ+μ*Real.sqrt c*z) ∂normal

def fullStep (c : ℝ) (f : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  if 1 < |x| then 1 + ⨅ μ : ℝ, strokeCost c f x μ else 0

/-- A summable explicit bound obtained from the stroke with fractional
size 1/(1+c). -/
def explicitBound (c x : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, min 1 (ENNReal.ofReal (x^2) * (ENNReal.ofReal (c/(1+c)))^k)

/-- The increasing finite-horizon construction gives a finite least solution
of the original unrestricted Gaussian Bellman equation. A stroke attains the
minimum at every point outside the hole. -/
theorem main : ∀ (c : ℝ), 0 < c →
    (∀ x : ℝ, value c x = fullStep c (value c) x ∧
      value c x ≤ explicitBound c x ∧ explicitBound c x < ∞) ∧
    (∀ x : ℝ, 1 < |x| → ∃ μ : ℝ, value c x = 1 + strokeCost c (value c) x μ) ∧
    (∀ w : ℝ → ℝ≥0∞, (∀ x, w x = fullStep c w x) → ∀ x, value c x ≤ w x) := by
  sorry

end OMA.S_mo_462635
