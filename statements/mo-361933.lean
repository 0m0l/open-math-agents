import Mathlib

/-!
# Total curvature of smooth closed curves in the unit disk

Source: https://mathoverflow.net/questions/361933
Question by Ivan Meir.
Credit: @Cameron-Lyons

We use a regular smooth parametrization with arbitrary period and positive speed.
The real line parametrizes the universal cover of the parameter circle. The unit tangent
has a smooth angle lift there, changing by an integer multiple of 2π per period.
Thus the length element is v dt and the absolute curvature element is |θ'| dt.
Multiple traversals and self intersections are allowed, as in the question.

We give the full attainable range through 4π, which determines the sharp infimum even
when no smooth curve attains it. Below 4π the two strict inequalities come from an
oppositely oriented pair of arcs joined by diameters, and a circle with an inward
notch. The second part characterizes every minimizer.
-/

namespace OMA.S_mo_361933

open Real
open scoped ContDiff

structure Curve where
  T : ℝ
  turn : ℤ
  X : ℝ → ℝ
  Y : ℝ → ℝ
  v : ℝ → ℝ
  θ : ℝ → ℝ
  period_pos : 0 < T
  speed_pos : ∀ t, 0 < v t
  smoothV : ContDiff ℝ ∞ v
  smoothθ : ContDiff ℝ ∞ θ
  perX : Function.Periodic X T
  perY : Function.Periodic Y T
  perV : Function.Periodic v T
  angle : ∀ t, θ (t + T) = θ t + 2 * π * turn
  velX : ∀ t, HasDerivAt X (v t * cos (θ t)) t
  velY : ∀ t, HasDerivAt Y (v t * sin (θ t)) t
  disk : ∀ t, (X t)^2 + (Y t)^2 ≤ 1

noncomputable def Curve.L (c : Curve) : ℝ := ∫ t in (0:ℝ)..c.T, c.v t

noncomputable def Curve.K (c : Curve) : ℝ := ∫ t in (0:ℝ)..c.T, |deriv c.θ t|

theorem main : ∀ L : ℝ, 2 * π < L → L < 4 * π →
    (∀ K : ℝ, K ≤ 4 * π →
      ((∃ c : Curve, c.L = L ∧ c.K = K) ↔
        K = 4 * π ∨ ∃ b : ℝ, 0 < b ∧ b < π ∧ K = 2 * π + 2 * b ∧
          (L < 4 + 2 * b ∨ (b < π / 2 ∧ L < 2 * π - b + 2 * tan (b / 2))))) ∧
    ∀ c : Curve, c.L = L →
      ((∀ d : Curve, d.L = L → c.K ≤ d.K) ↔
        2 * π + 4 ≤ L ∧
          ((c.turn = 2 ∧ ∀ t, 0 ≤ deriv c.θ t) ∨
           (c.turn = -2 ∧ ∀ t, deriv c.θ t ≤ 0))) := by
  sorry

end OMA.S_mo_361933
