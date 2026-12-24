import Mathlib

/-!
# Upper bound on the maxima of ratio of expectation of quantities under Gaussian measure

Source: https://mathoverflow.net/questions/140407
Credit: @bufoproover

Fix positive reals λ and η, an anchor h⋆ ∈ ℝ, and a nonnegative Lipschitz
bound L. For u : ℝ → ℝ, let Δ(u) be the integral of
u(h) exp(−η u(h)) exp(−λ h²/2) divided by the integral of
exp(−η u(h)) exp(−λ h²/2). Both integrals are over all of ℝ with
respect to Lebesgue measure, with no Gaussian normalization factor.

Find a finite upper bound on P₀, the supremum of Δ(u) over all u such
that u(h⋆) = 0 and u has Lipschitz constant at most L in the Euclidean
metric. There is no sign restriction on u. Integrability and positivity
of the denominator are consequences of the hypotheses, not additional
conditions on admissibility.

No particular formula for the bound is prescribed, and the supremum
need not be attained. Since the admissible set includes the zero function,
the existence of a finite upper bound is expressed by requiring that
the real `sSup` of the admissible ratios be their least upper bound.
-/

namespace OMA.S_mo_140407

open MeasureTheory

noncomputable def delta (lam eta : ℝ) (u : ℝ → ℝ) : ℝ :=
  (∫ h : ℝ, u h * Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2))) /
    (∫ h : ℝ, Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2)))

def admissibleRatios (lam eta hstar : ℝ) (L : NNReal) : Set ℝ :=
  {r | ∃ u : ℝ → ℝ, u hstar = 0 ∧ LipschitzWith L u ∧ r = delta lam eta u}

def Claim : Prop :=
    ∀ (lam eta hstar : ℝ) (L : NNReal), 0 < lam → 0 < eta →
      let S := admissibleRatios lam eta hstar L
      IsLUB S (sSup S)


theorem main : Claim := by
  sorry

end OMA.S_mo_140407
