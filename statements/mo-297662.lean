import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Convolution

/-!
# Functional Taylor expansion for differential entropy

Source: https://mathoverflow.net/questions/297662 (AD1984).
Credit: @diam5752. Mathematical argument and Lean formalization prepared with
ChatGPT/Codex (GPT-6 Astra Pro).

The source asks for assumptions behind an unweighted L2 quadratic remainder,
including when the target is a compactly supported density convolved with a
Gaussian. We read the big-O assertion locally in the comparison density g,
with f fixed. The negative assertion supplies a single sequence converging in
L2 whose remainder fails every eventual quadratic bound.

The positive assertions identify the exact remainder and give a weighted
chi-squared bound and a common-support lower-density sufficient condition.
The negative assertion retains every compactly supported density p, every
Gaussian mean, and every nonzero variance. The constructed comparisons have
finite entropy, cross-entropy, relative entropy, and squared L2 integrals.
It does not assert failure for every estimator with additional assumptions,
or that the comparison sequence is a particular kernel estimator.

All densities and entropy expressions use Lebesgue integrals. Integrability
is explicit. The squared L2 distance is its defining integral of (f-g)^2.
Bounded support on the real line is allowed almost everywhere.
-/

noncomputable section

namespace OMA.S_mo_297662

open MeasureTheory Set Filter
open scoped Topology Convolution NNReal

def entropy {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) : ℝ :=
  - ∫ x, f x * Real.log (f x) ∂μ

def linearTerm {α : Type*} [MeasurableSpace α] (μ : Measure α) (f g : α → ℝ) : ℝ :=
  ∫ x, (Real.log (g x) + 1) * (g x - f x) ∂μ

def kl {α : Type*} [MeasurableSpace α] (μ : Measure α) (f g : α → ℝ) : ℝ :=
  ∫ x, f x * Real.log (f x / g x) ∂μ

def sqdist {α : Type*} [MeasurableSpace α] (μ : Measure α) (f g : α → ℝ) : ℝ :=
  ∫ x, (f x - g x)^2 ∂μ

def remainder {α : Type*} [MeasurableSpace α] (μ : Measure α) (f g : α → ℝ) : ℝ :=
  entropy μ f - entropy μ g - linearTerm μ f g

structure Comparison (f g : ℝ → ℝ) : Prop where
  integrable : Integrable g
  positive : ∀ x, 0 < g x
  normalized : ∫ x, g x = 1
  entropy_integrable : Integrable (fun x => g x * Real.log (g x))
  cross_integrable : Integrable (fun x => f x * Real.log (g x))
  kl_integrable : Integrable (fun x => f x * Real.log (f x / g x))
  square_integrable : Integrable (fun x => (f x - g x)^2)

theorem main :
    (∀ f g : ℝ → ℝ,
      Integrable f → Integrable g → (∫ x, f x = 1) → (∫ x, g x = 1) →
      Integrable (fun x => f x * Real.log (f x)) →
      Integrable (fun x => g x * Real.log (g x)) →
      Integrable (fun x => f x * Real.log (g x)) →
      Integrable (fun x => (f x - g x)^2 / g x) →
      (∀ᵐ x, 0 ≤ f x ∧ 0 < g x) →
      remainder volume f g = -kl volume f g ∧
        |remainder volume f g| ≤ ∫ x, (f x - g x)^2 / g x) ∧
    (∀ (f g : ℝ → ℝ) (m : ℝ), 0 < m →
      Integrable f → Integrable g → (∫ x, f x = 1) → (∫ x, g x = 1) →
      Integrable (fun x => f x * Real.log (f x)) →
      Integrable (fun x => g x * Real.log (g x)) →
      Integrable (fun x => f x * Real.log (g x)) →
      Integrable (fun x => (f x - g x)^2) →
      (∀ᵐ x, (f x = 0 ∧ g x = 0) ∨ (0 ≤ f x ∧ m ≤ g x)) →
      |remainder volume f g| ≤ sqdist volume f g / m) ∧
    (∀ (p : ℝ → ℝ) (R : ℝ) (v : ℝ≥0) (m : ℝ),
      Integrable p → (∀ᵐ x, 0 ≤ p x) → (∫ x, p x = 1) →
      (∀ᵐ x, R < |x| → p x = 0) → v ≠ 0 →
      let f := p ⋆ ProbabilityTheory.gaussianPDFReal m v
      ∃ g : ℕ → ℝ → ℝ,
        (∀ n, Comparison f (g n)) ∧
        Tendsto (fun n => sqdist volume f (g n)) atTop (𝓝 0) ∧
        ∀ C : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
          C * sqdist volume f (g n) < |remainder volume f (g n)|) := by
  sorry

end OMA.S_mo_297662
