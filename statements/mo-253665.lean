import Mathlib

/-!
# Property of Lie Algebroid Morphism?
Source: https://mathoverflow.net/questions/253665

The proposed pointwise implication is false already for the tangent Lie algebroid
of the real line, with both the bundle morphism and base map the identity. In
its standard trivialization, smooth sections are smooth functions and the
bracket is `f g' - g f'`. The theorem below gives a smooth counterexample to
that pointwise implication.
-/

namespace OMA.S_mo_253665

noncomputable def tangentBracket (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x * deriv g x - g x * deriv f x

theorem main :
    ¬ (∀ (α β α' β' : ℝ → ℝ) (x : ℝ),
        ContDiff ℝ ⊤ α → ContDiff ℝ ⊤ β →
        ContDiff ℝ ⊤ α' → ContDiff ℝ ⊤ β' →
        α x = α' x → β x = β' x →
          tangentBracket α β x = tangentBracket α' β' x) := by
  sorry

end OMA.S_mo_253665
