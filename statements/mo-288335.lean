import Mathlib

/-!
# Lavrentiev phenomenon with minimizers in both classes
Source: https://mathoverflow.net/questions/288335

The asker wants a one-dimensional integral functional `F(y) = ∫ f(t, y, y') dt` that shows the
Lavrentiev phenomenon (the infimum over Lipschitz functions is strictly larger than the infimum
over `W^{1,1}`) and such that both infima are attained.

Setting: interval `[0,1]`, boundary values `y(0) = 0`, `y(1) = 1`. `W^{1,1}([0,1])` is the class of
absolutely continuous functions (`AbsolutelyContinuousOnInterval`), the Lipschitz class is
`LipschitzOnWith K y (Icc 0 1)` for some `K`.  The cost is the Lebesgue integral of the integrand
`f t (y t) (deriv y t)` (as an element of `[0, ∞]`; the integrand is nonnegative, so nothing is lost).

Claim (answer: yes).  There is a continuous nonnegative integrand `f` and a Lipschitz `yL` and an
absolutely continuous `yW` (both with the boundary values) such that `yL` minimizes the cost among
all Lipschitz competitors (and its cost is finite), `yW` minimizes the cost among all absolutely
continuous competitors, and `cost yW < cost yL`.  Since every Lipschitz function is absolutely
continuous, this is exactly the Lavrentiev gap with both infima attained.  (The witness integrand is continuous but not coercive or
smooth; it is the positive part of the derivative of `y^6 / (2 t^2)` along the curve, the
Manià-type mechanism with exact minimizers `y = t` (Lipschitz, cost `1/2`) and `y = t^(1/3)`
(cost `0`).)
-/

namespace OMA.S_mo_288335

/-- The cost (integral functional) with integrand `f`, as an element of `[0, ∞]`. -/
noncomputable def cost (f : ℝ → ℝ → ℝ → ℝ) (y : ℝ → ℝ) : ENNReal :=
  ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (f t (y t) (deriv y t))

/-- Lipschitz competitors on `[0,1]` with boundary values `0` and `1`. -/
def IsLipCompetitor (y : ℝ → ℝ) : Prop :=
  (∃ K : NNReal, LipschitzOnWith K y (Set.Icc 0 1)) ∧ y 0 = 0 ∧ y 1 = 1

/-- `W^{1,1}` (absolutely continuous) competitors on `[0,1]` with boundary values `0` and `1`. -/
def IsW11Competitor (y : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval y 0 1 ∧ y 0 = 0 ∧ y 1 = 1

theorem main : ∃ f : ℝ → ℝ → ℝ → ℝ,
    (∀ t y p, 0 ≤ f t y p) ∧
    Continuous (fun x : ℝ × ℝ × ℝ => f x.1 x.2.1 x.2.2) ∧
    ∃ yL yW : ℝ → ℝ, IsLipCompetitor yL ∧ IsW11Competitor yW ∧
      cost f yL ≠ ⊤ ∧
      (∀ y, IsLipCompetitor y → cost f yL ≤ cost f y) ∧
      (∀ y, IsW11Competitor y → cost f yW ≤ cost f y) ∧
      cost f yW < cost f yL := by
  sorry

end OMA.S_mo_288335
