import Mathlib

/-!
# A graph of bounded weak mean curvature without C¹,¹ regularity
Source: https://mathoverflow.net/questions/394033
Credit: @asieke

Use the graph formula for twice scalar mean curvature, with either
choice of orientation. The weak derivative condition is stated on
every coordinate line with integration by parts on arbitrary intervals.
It implies the distributional identity by Fubini. We give a global
epigraph, continuous partial derivatives, failure of a local Lipschitz
estimate for a partial at the origin, and a pointwise uniform bound on
both summands of the weak curvature. No boundedness of the domain
was assumed in the question.
-/

namespace OMA.S_mo_394033
open Set MeasureTheory
noncomputable section

abbrev Plane := ℝ × ℝ

def epigraph (u : Plane → ℝ) : Set (Plane × ℝ) :=
  {z | u z.1 < z.2}

def component (p q : Plane → ℝ) (x : Plane) : ℝ :=
  p x / Real.sqrt (1 + p x ^ 2 + q x ^ 2)

/-- A pointwise derivative with the weak identity on each interval. -/
def WeakLine (f g : ℝ → ℝ) : Prop :=
  Continuous g ∧ (∀ x, HasDerivAt f (g x) x) ∧
    ∀ a b : ℝ, ∀ φ φ' : ℝ → ℝ, Continuous φ' → (∀ x, HasDerivAt φ (φ' x) x) →
      (∫ x in a..b, f x * φ' x) =
        f b * φ b - f a * φ a - ∫ x in a..b, g x * φ x

theorem main :
    ∃ u p q A B : Plane → ℝ,
      IsOpen (epigraph u) ∧ IsConnected (epigraph u) ∧
      frontier (epigraph u) = {z : Plane × ℝ | u z.1 = z.2} ∧
      Continuous u ∧ Continuous p ∧ Continuous q ∧
      (∀ x y, HasDerivAt (fun t => u (t,y)) (p (x,y)) x ∧
        HasDerivAt (fun t => u (x,t)) (q (x,y)) y) ∧
      (∀ r C : ℝ, 0 < r → ∃ z : Plane, 0 < ‖z‖ ∧ ‖z‖ < r ∧
        C * ‖z‖ < |p z - p 0|) ∧
      (∀ y, WeakLine (fun t => component p q (t,y)) (fun t => A (t,y))) ∧
      (∀ x, WeakLine (fun t => component q p (x,t)) (fun t => B (x,t))) ∧
      (∀ z, |A z| ≤ 70 ∧ |B z| ≤ 70 ∧ |(A z + B z) / 2| ≤ 70) := by
  sorry

end
end OMA.S_mo_394033
