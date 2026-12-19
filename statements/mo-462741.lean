import Mathlib

/-!
# Fourier multiplier on $L^1$

Source: https://mathoverflow.net/questions/462741 (Bazin, 23 January 2024)
Credit: @sobrien032

Question (MathOverflow 462741). "On the Wikipedia page
(https://en.wikipedia.org/wiki/Multiplier_(Fourier_analysis)#Boundedness_on_L1_or_L%E2%88%9E),
one can read that an iff condition for L1 boundedness of the Fourier multiplier m(D) is that
$$
\hat m\quad\text{ is a Borel measure with finite total mass. }
$$
There is no reference. Is that true ?"

`main` states the affirmative answer.

Conventions:
* The setting is complex-valued Fourier analysis on Euclidean space with Lebesgue measure,
  in every positive finite dimension. As usual for a Fourier multiplier symbol, `m` is
  essentially bounded and is used up to equality almost everywhere.
* The multiplier acts by `𝓕 g = m * 𝓕 f` almost everywhere. Boundedness on L¹ means that
  every integrable input `f` has such an integrable output `g`, with one uniform L¹ bound.
  The Fourier transform on L¹ is injective up to equality almost everywhere, so the equation
  determines the output.
* The Fourier transform uses Mathlib's negative-exponential convention. The Fourier
  transform of the symbol is taken as a tempered distribution, tested against every
  complex Schwartz function. The measure is a complex Borel measure, with finite
  total variation. Its integral uses complex multiplication as a real bilinear pairing.
* The reference request is bibliographic and is omitted from the proposition.
-/

namespace OMA.S_mo_462741

open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Boundedness of the Fourier multiplier on complex-valued L¹. -/
def BoundedOnL1 (m : E → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E → ℂ, Integrable f →
    ∃ g : E → ℂ, Integrable g ∧ (∫ x, ‖g x‖) ≤ C * (∫ x, ‖f x‖) ∧
      ∀ᵐ ξ ∂(volume : Measure E), 𝓕 g ξ = m ξ * 𝓕 f ξ

/-- A finite Borel measure represents the distributional Fourier transform of the symbol. -/
def FourierIsFiniteMeasure (m : E → ℂ) : Prop :=
  ∃ μ : ComplexMeasure E, IsFiniteMeasure μ.variation ∧ ∀ φ : 𝓢(E, ℂ),
    (∫ ξ, m ξ * (𝓕 φ) ξ) = μ.integral φ (ContinuousLinearMap.mul ℝ ℂ)

/-- The L¹ Fourier multiplier criterion in every positive Euclidean dimension. -/
theorem main : ∀ n : ℕ, 0 < n → ∀ m : EuclideanSpace ℝ (Fin n) → ℂ,
    MemLp m ∞ volume → (BoundedOnL1 m ↔ FourierIsFiniteMeasure m) := by
  sorry

end OMA.S_mo_462741
