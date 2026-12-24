import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A generalization of the Weierstrass transform

Source: https://mathoverflow.net/questions/430482 (Mirar).
Credit: @samuelkahessay

Does smoothness of the coefficient suffice for a Weierstrass-type
integral representation of the time-one solution on the whole line?
The coefficient is real and smooth, without a strict positivity
hypothesis. The author asks about the need for positivity in the comments.
The uniformly parabolic version has an additional hypothesis.

Use bounded continuous initial data, the usual whole-line heat equation
setting. A kernel is an ordinary density against Lebesgue measure as in
the question, independent of the input. Its normalization is absorbed
in the kernel. A measure-valued kernel would pose a different question.
We ask for existence and allow any boundary conditions at infinity that
produce such a classical solution. Uniqueness is not required.
-/

namespace OMA.S_mo_430482

open MeasureTheory
open scoped ContDiff

/-- Time is the first argument. The differential equation holds pointwise
in the interior, with continuous traces at both ends of the time interval. -/
def HeatEvolution (φ f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x, u 0 x = f x) ∧
  ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Set.Icc 0 1 ×ˢ Set.univ) ∧
  ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContDiff ℝ 2 (u t) ∧
    ∀ x : ℝ, HasDerivAt (fun s => u s x) (φ x * deriv (deriv (u t)) x) t

/-- An integral transform giving the solution at time one for all inputs. -/
def Represents (φ : ℝ → ℝ) (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → (∃ M : ℝ, ∀ x, |f x| ≤ M) →
    ∃ u : ℝ → ℝ → ℝ, HeatEvolution φ f u ∧
      ∀ x : ℝ, Integrable (fun y => f y * K x y) ∧
        u 1 x = ∫ y : ℝ, f y * K x y

theorem main : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → ∃ K : ℝ → ℝ → ℝ, Represents φ K := by
  sorry

end OMA.S_mo_430482
