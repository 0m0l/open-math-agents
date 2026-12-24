import Mathlib

/-!
# Involutions on $D^4$ with a fixed arc

Source: https://mathoverflow.net/questions/386964
Credit: @qadmium
The fixed set is an arc, as in the discussion of the quotient of its exterior. For smooth involutions it is a proper smooth submanifold (compare Boyle–Chen–Conway, arXiv:2512.22724, Theorem 10.1(1)). An injective continuous parametrization of the compact interval records its image. Smooth maps of the closed ball are represented by extensions near it. Neither the conjugacy nor its smooth inverse is prescribed on the boundary.
-/

namespace OMA.S_mo_386964

open scoped ContDiff
open Set

abbrev E := EuclideanSpace ℝ (Fin 4)

def disk : Set E := Metric.closedBall 0 1

noncomputable def standard (x : E) : E :=
  WithLp.toLp 2 (fun i : Fin 4 => if i = 3 then x i else -x i)

def SmoothSelfMap (f : E → E) : Prop :=
  MapsTo f disk disk ∧
    ∃ U : Set E, IsOpen U ∧ disk ⊆ U ∧ ContDiffOn ℝ ∞ f U

def FixedArc (f : E → E) : Prop :=
  ∃ a : unitInterval → E, Continuous a ∧ Function.Injective a ∧
    {x ∈ disk | f x = x} = range a ∧
    ∀ t, ‖a t‖ = 1 ↔ t = 0 ∨ t = 1

def SmoothlyStandard (f : E → E) : Prop :=
  ∃ h k : E → E, SmoothSelfMap h ∧ SmoothSelfMap k ∧ InvOn k h disk disk ∧
    ∀ x ∈ disk, h (f x) = standard (h x)

theorem main :
    ∃ f : E → E, SmoothSelfMap f ∧ (∀ x ∈ disk, f (f x) = x) ∧
      (∀ x ∈ Metric.ball (0 : E) 1, LinearMap.det (fderiv ℝ f x).toLinearMap < 0) ∧
      FixedArc f ∧ ¬ SmoothlyStandard f := by
  sorry

end OMA.S_mo_386964
