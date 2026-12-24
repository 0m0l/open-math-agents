import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Analytic.Composition

/-!
Source: https://mathoverflow.net/questions/467114
Credit: @Kay0k1

Obstruction to forced analyticity for flat G-structures. If G contains
the entire transvection line I + t v ⊗ l, with l(v) = 0, then there is
a smooth global diffeomorphism preserving the constant reduction which
is not analytic at the origin. Thus even flatness cannot force all
G-coordinate changes to be analytic. G is given by a membership predicate
on continuous linear maps. The map u splits l and m extracts the v
coordinate on the shear plane. We prove the assertion by differentiating
an explicit shear and restricting it to the line u. This gives a necessary
condition for automatic analyticity, not a classification of all groups.
-/

namespace OMA.S_mo_467114

open scoped ContDiff

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (G : Set (E →L[ℝ] E)) (l m : E →L[ℝ] ℝ) (v : E) (u : ℝ →L[ℝ] E),
      l v = 0 → m v = 1 → (∀ t, l (u t) = t) → (∀ t, m (u t) = 0) →
      (∀ t : ℝ, ContinuousLinearMap.id ℝ E + (t • l).smulRight v ∈ G) →
      ∃ f g : E → E, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
        ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
        (∀ x, fderiv ℝ f x ∈ G) ∧ ¬ AnalyticAt ℝ f 0 := by
  sorry

end OMA.S_mo_467114
