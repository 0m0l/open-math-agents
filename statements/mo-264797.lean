import Mathlib

/-!
# Solving a nonlinear integral equation for a distribution function

Source: https://mathoverflow.net/questions/264797
Credit: @bufoproover

Given a probability density g supported on [0, ∞), solve for a probability
distribution function F satisfying, for every real x ≥ 0,
F(x) = exp(−η [1 − ∫₀ˣ F(x − y) g(y) dy]).
The post asks for an analytical or numerical solution. Its example of adding
exp(−η) to a linear combination of gamma distribution functions with shape
parameters 1 through n is an attempted approximation, not a constraint on F.

No range for η is specified in the post, so η is treated as real. The density g
is Lebesgue integrable, nonnegative almost everywhere, zero almost everywhere
below zero, and has integral one. A solution is the right-continuous CDF of a
probability measure giving no mass to (−∞, 0), with an atom at zero allowed.
The equation is pointwise, including at zero, and the integral is Lebesgue
integration over [0, x].

The statement gives the parameter range for a solution and a way to obtain
one in that range: start at index zero with F₀(x) = 1 for x ≥ 0, then obtain
Fₙ₊₁ by applying the right-hand side to Fₙ. Each iterate is itself a CDF of a
probability measure on [0, ∞), and the iterates converge pointwise to a solution.
-/

namespace OMA.S_mo_264797

open MeasureTheory
open scoped Topology

def IsSupportedCDF (F : ℝ → ℝ) : Prop :=
  ∃ μ : Measure ℝ,
    IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ F = ⇑(ProbabilityTheory.cdf μ)

noncomputable def equationRhs (η : ℝ) (g F : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-η * (1 - ∫ y in Set.Icc 0 x, F (x - y) * g y))

def IsSolution (η : ℝ) (g F : ℝ → ℝ) : Prop :=
  IsSupportedCDF F ∧ ∀ x : ℝ, 0 ≤ x → F x = equationRhs η g F x

theorem main :
    ∀ (η : ℝ) (g : ℝ → ℝ),
      Integrable g →
      (∀ᵐ y ∂volume, 0 ≤ g y) →
      (∀ᵐ y ∂volume, y < 0 → g y = 0) →
      (∫ y, g y) = 1 →
      ((∃ F : ℝ → ℝ, IsSolution η g F) → η ∈ Set.Icc (0 : ℝ) 1) ∧
      (η ∈ Set.Icc (0 : ℝ) 1 →
        ∃ (F : ℝ → ℝ) (A : ℕ → ℝ → ℝ),
          IsSolution η g F ∧
          (∀ n : ℕ, IsSupportedCDF (A n)) ∧
          (∀ x : ℝ, 0 ≤ x → A 0 x = 1) ∧
          (∀ (n : ℕ) (x : ℝ), 0 ≤ x → A (n + 1) x = equationRhs η g (A n) x) ∧
          (∀ x : ℝ, 0 ≤ x →
            Filter.Tendsto (fun n : ℕ => A n x) Filter.atTop (𝓝 (F x)))) := by
  sorry

end OMA.S_mo_264797
