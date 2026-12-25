import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two control balls need not be locally comparable for a selected bracket family

Source: https://mathoverflow.net/questions/251363/the-relationship-about-sub-unit-ball-and-sub-elliptic-ball
Here the scalar fields on the smooth bounded interval are 1 and 2x. The chosen
family consists of their bracket alone, with formal degree two. These are the
two selection conditions explicitly stated in the question.
-/

namespace OMA.S_mo_251363

open Filter MeasureTheory Set

abbrev domain : Set ℝ := Ioo (-1) 1

def xOne (_ : ℝ) : ℝ := 1
def xTwo (x : ℝ) : ℝ := 2 * x
def chosen (_ : ℝ) : ℝ := 2

noncomputable def bracket (f g : ℝ → ℝ) (x : ℝ) : ℝ := f x * deriv g x - g x * deriv f x

def subunitBall (r y : ℝ) : Prop :=
  ∃ T : ℝ, 0 ≤ T ∧ T < r ∧ ∃ γ a b : ℝ → ℝ,
    AbsolutelyContinuousOnInterval γ 0 T ∧ MapsTo γ (Icc 0 T) domain ∧
    γ 0 = 0 ∧ γ T = y ∧
    ∀ᵐ t ∂volume, t ∈ Ioc 0 T →
      deriv γ t = a t * xOne (γ t) + b t * xTwo (γ t) ∧ a t ^ 2 + b t ^ 2 ≤ 1

def weightedBall (r y : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ ∃ γ a : ℝ → ℝ,
    AbsolutelyContinuousOnInterval γ 0 1 ∧ MapsTo γ (Icc 0 1) domain ∧
    γ 0 = 0 ∧ γ 1 = y ∧
    ∀ᵐ t ∂volume, t ∈ Ioc (0 : ℝ) 1 →
      deriv γ t = a t * chosen (γ t) ∧ |a t| < δ ^ 2

/-- Both families span at each point. The chosen field is a bracket of length two
and its only internal bracket is zero, so the filtered bracket-closure condition holds.
Even at the single center zero there is no uniform dilation of the weighted ball
that contains the original ball at all sufficiently small radii. -/
def conclusion : Prop :=
  ContDiff ℝ ⊤ xOne ∧ ContDiff ℝ ⊤ xTwo ∧ ContDiff ℝ ⊤ chosen ∧
  (∀ x ∈ domain, (∀ v : ℝ, ∃ a b : ℝ, a * xOne x + b * xTwo x = v) ∧
      (∀ v : ℝ, ∃ a : ℝ, a * chosen x = v)) ∧
  (∀ x ∈ domain, bracket xOne xTwo x = chosen x ∧ bracket chosen chosen x = 0) ∧
  (∀ C ε : ℝ, 0 < C → 0 < ε → ∃ r y : ℝ, 0 < r ∧ r < ε ∧
      subunitBall r y ∧ ¬ weightedBall (C * r) y)

theorem main : conclusion := by sorry

end OMA.S_mo_251363
