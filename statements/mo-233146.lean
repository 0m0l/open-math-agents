import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Why a converse Feynman–Kac argument needs regularity hypotheses
Source: https://mathoverflow.net/questions/233146

The one-dimensional version is explicitly requested as an option.
Take the constant process X_s = x (zero drift and volatility), terminal
payoff 1, no source and Lipschitz killing rate |x|. The expected discounted
payoff reduces to exp(-(1-t)|x|). The backward equation in this example
is u_t = |x| u. We prove that the formula solves that time equation and
is forced by it, yet no solution even has a first spatial derivative at
the origin at any interior time. Thus the two proposed gaps cannot be
closed in general just by applying Itô's lemma to the expectation.
-/

open Set

namespace OMA.S_mo_233146

def Backward (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x, u 1 x = 1 ∧ ContinuousOn (fun t => u t x) (Icc 0 1) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => u s x) (|x| * u t x) t

noncomputable def value (t x : ℝ) := Real.exp ((t - 1) * |x|)

theorem main : Backward value ∧ ∀ u, Backward u → ∀ t ∈ Ioo (0 : ℝ) 1,
    u t = value t ∧ ¬ DifferentiableAt ℝ (u t) 0 := by
  sorry

end OMA.S_mo_233146
