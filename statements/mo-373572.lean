import Mathlib

/-!
# Are one-parameter analytic families almost everywhere Morse?
Source: https://mathoverflow.net/questions/373572

QUESTION: Do Morse endpoint slices of an analytic family on a compact
real-analytic manifold force almost every slice to be Morse, even if all
slices are assumed nonconstant?
ANSWER: No. The circle family F(t, z) = (Re z - 2 t^2)^3, the cube of the
whole difference "real coordinate minus twice the squared parameter", has
nonconstant slices, Morse endpoints, and degenerate critical points on an
open interval of parameters.
HOW THE LEAN STATEMENT ENCODES IT: The unit circle is the compact analytic
manifold. In its angle parametrization, vanishing first derivative defines
a critical point and nonvanishing second derivative defines nondegeneracy.
The family is jointly analytic on the product, including across both
endpoints. Almost everywhere is with respect to Lebesgue measure restricted
to the parameter interval. The question about alternative assumptions is
outside the scope of the counterexample. There is no answer on the supplied page.
-/

namespace OMA.S_mo_373572

open scoped Manifold ContDiff
open MeasureTheory Set

def MorseOnCircle (g : Circle → ℝ) : Prop :=
  ∀ θ : ℝ, deriv (fun u => g (Circle.exp u)) θ = 0 →
    deriv (deriv (fun u => g (Circle.exp u))) θ ≠ 0

theorem main :
    ∃ F : ℝ × Circle → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ω F ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, ∃ x y : Circle, F (t, x) ≠ F (t, y)) ∧
      MorseOnCircle (fun z => F (-1, z)) ∧
      MorseOnCircle (fun z => F (1, z)) ∧
      ¬ ∀ᵐ t ∂volume.restrict (Icc (-1 : ℝ) 1),
        MorseOnCircle (fun z => F (t, z)) := by
  sorry

end OMA.S_mo_373572
