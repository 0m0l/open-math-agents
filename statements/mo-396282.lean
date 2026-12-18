import Mathlib

/-!
# Denjoy–Perron integrability of a.e. derivatives of continuous $VBG_*$ functions

Source: https://mathoverflow.net/questions/396282 (David Manolis, 2021-06-27; CC BY-SA).
Credit: @Toolbloxindex

If $f:[a, b] \rightarrow \mathbb{R}$ coincides a.e. with the derivative of a continuous $VBG_*$ function $F:[a, b] \rightarrow \mathbb{R}$, is it then the case that $f$ is Denjoy–Perron integrable?

Conventions: The endpoints are real and satisfy $a ≤ b$. The functions are represented
by real-valued extensions to the real line. All conditions depend only on their restrictions
to the closed interval. Continuity is `ContinuousOn` and a.e. means for Lebesgue measure
restricted to the interval. `HasDerivWithinAt` asserts a finite derivative with value $f(x)$.
For $VBG_*$, the interval is a union of pieces indexed by the natural numbers. On each
piece there is a uniform finite bound for the sum of oscillations on any finite family
of closed intervals with pairwise disjoint interiors and both endpoints in that piece.
Oscillation is the extended metric diameter of the image of the whole closed subinterval.
Denjoy–Perron integrability is Mathlib's Henstock gauge integrability with volume on a
one-dimensional box indexed by `Fin 1`. Every real-valued function is integrable on a
singleton interval, with integral zero.

Not stated here: The discussion of variational measures and $ACG_*$, recovery of $F$ by
integration, the cases based on the measure of the image of the infinite-derivative set,
the proposed singular decomposition, and the edit reporting a counterexample.
-/

namespace OMA.S_mo_396282

open MeasureTheory
open scoped BigOperators ENNReal NNReal

/-- Bounded restricted variation on a set, using the oscillation on each whole
subinterval whose endpoints are in the set. -/
def HasBoundedRestrictedVariationOn (F : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∃ bound : ℝ≥0, ∀ (n : ℕ) (lower upper : Fin n → s),
    (((∀ i, (lower i : ℝ) ≤ (upper i : ℝ)) ∧
        Pairwise (fun i j =>
          Disjoint (Set.Ioo (lower i : ℝ) (upper i : ℝ))
            (Set.Ioo (lower j : ℝ) (upper j : ℝ)))) →
      (∑ i, Metric.ediam (F '' Set.Icc (lower i : ℝ) (upper i : ℝ))) ≤ (bound : ℝ≥0∞))

/-- A set is covered by countably many pieces of bounded restricted variation for the
given function. -/
def IsVBGStarOn (F : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∃ pieces : ℕ → Set ℝ, (⋃ k, pieces k) = s ∧
    ∀ k, HasBoundedRestrictedVariationOn F (pieces k)

/-- Denjoy–Perron integrability on a closed real interval, expressed as Henstock
integrability in dimension one, with a separate case for a singleton interval. -/
def DenjoyPerronIntegrableOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  a = b ∨ ∃ h : a < b,
    BoxIntegral.Integrable (⟨fun _ => a, fun _ => b, fun _ => h⟩ : BoxIntegral.Box (Fin 1))
      BoxIntegral.IntegrationParams.Henstock (fun x => f (x 0)) BoxIntegral.BoxAdditiveMap.volume

theorem main :
    ∀ (a b : ℝ) (_ : a ≤ b) (f : ℝ → ℝ),
      ((∃ F : ℝ → ℝ, ContinuousOn F (Set.Icc a b) ∧ IsVBGStarOn F (Set.Icc a b) ∧
          (∀ᵐ x ∂(volume.restrict (Set.Icc a b)), HasDerivWithinAt F (f x) (Set.Icc a b) x)) →
        DenjoyPerronIntegrableOn f a b) := by
  sorry

end OMA.S_mo_396282
