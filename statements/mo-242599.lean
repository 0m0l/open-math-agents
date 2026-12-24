import Mathlib

/-!
# Products of strictly singular operators on Lp[0,1] or on C[0,1]

Source: https://mathoverflow.net/questions/242599
Asker: Dongyang Chen
Credit: @evnsnclr

Chen asks for a proof of Milman's result that the composition of any two
strictly singular operators on either of these spaces is compact.

In the sentence stating Milman's result, the interval is [0,1] and the exponent
range is 1 ≤ p < ∞. We use Lebesgue measure restricted to that interval for Lp
and the supremum norm on continuous functions for C. We interpret operators on
each space as bounded linear endomorphisms, with product given by composition.
The sentence leaves the scalar field implicit, so we use the usual real and
complex conventions, represented by Mathlib's RCLike. Strict singularity means
that the operator is bounded below on no infinite-dimensional closed linear
subspace. Compactness uses Mathlib's IsCompactOperator.

Bill Johnson gives the C[0,1] argument and a reference for the Lp argument.
https://mathoverflow.net/questions/242599#comment598465_242599

Sanity checks used exact rational arithmetic on f(x) = 1 + x. At p = 1 and
p = 2 the rank-one projection onto the constant average returned 3/2. On
C[0,1] the projection onto the constant value at zero returned 1. In each
case, the computed output norm was at most the input norm, and composing
the projection with itself returned the same constant as a single application.
-/

namespace OMA.S_mo_242599

open MeasureTheory
open scoped ENNReal

/-- No restriction to an infinite-dimensional closed subspace is bounded below. -/
def IsStrictlySingular {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (T : E →L[𝕜] E) : Prop :=
  ∀ M : Submodule 𝕜 E, IsClosed (M : Set E) → ¬FiniteDimensional 𝕜 M →
    ¬∃ c : ℝ, 0 < c ∧ ∀ x : M, c * ‖(x : E)‖ ≤ ‖T (x : E)‖

/-- Every composition of two strictly singular endomorphisms is compact. -/
def CompactProducts (𝕜 E : Type) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] : Prop :=
  ∀ S T : E →L[𝕜] E, IsStrictlySingular S → IsStrictlySingular T →
    IsCompactOperator (S.comp T : E → E)

theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜],
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p < ⊤ →
        CompactProducts 𝕜 (Lp 𝕜 p (volume.restrict unitInterval))) ∧
      CompactProducts 𝕜 C(unitInterval, 𝕜) := by
  sorry

end OMA.S_mo_242599
