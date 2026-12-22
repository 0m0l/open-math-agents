import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Geodesic confluence and a local reach bound

Source: https://mathoverflow.net/questions/39617/geodesic-confluence-as-witness-to-a-local-extrinsic-bound

Scope: the full main inequality, with both lengths allowed to differ. On a smooth closed
embedded surface in Euclidean three-space, choose a unit normal at each point. For a unit-speed
curve, normal ambient acceleration is the embedded geodesic equation. The theorem uses just
these data, and so also applies to any set equipped with the stated unit normals and curves.
The upper bound on local reach is written as the nonexistence of two empty tangent balls
of any common radius above the bound. A smaller ball with the same normal and tangency point
is contained in any larger such ball, so the condition is equivalent to bounding the smaller
of the two maximal radii used in the question.
-/

namespace OMA.S_mo_39617

open Set

abbrev Ambient := EuclideanSpace ℝ (Fin 3)

/-- Both open balls of radius `r`, centered normally from `x`, avoid `S`. -/
def RollingPair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set E) (x n : E) (r : ℝ) : Prop :=
  ∀ y ∈ S, r ≤ ‖y - (x + r • n)‖ ∧ r ≤ ‖y - (x - r • n)‖

/-- The ambient parametrization of a unit-speed geodesic restricted to `[0,L]`. -/
structure UnitSpeedSurfaceGeodesic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set E) (n : E → E) (L : ℝ) where
  pos : ℝ → E
  vel : ℝ → E
  acc : ℝ → E
  in_surface : MapsTo pos (Icc 0 L) S
  deriv_pos : ∀ t ∈ Icc 0 L, HasDerivAt pos (vel t) t
  deriv_vel : ∀ t ∈ Icc 0 L, HasDerivAt vel (acc t) t
  cont_acc : ContinuousOn acc (Icc 0 L)
  unit_speed : ∀ t ∈ Icc 0 L, ‖vel t‖ = 1
  normal_acc : ∀ t ∈ Icc 0 L, ∃ k : ℝ, acc t = k • n (pos t)

theorem main :
    ∀ (S : Set Ambient) (n : Ambient → Ambient) (A B : ℝ),
      (∀ x ∈ S, ‖n x‖ = 1) → 0 < A → 0 < B →
      ∀ (a : UnitSpeedSurfaceGeodesic S n A) (b : UnitSpeedSurfaceGeodesic S n B),
        a.pos 0 = b.pos 0 → a.pos A = b.pos B → a.vel 0 ≠ b.vel 0 →
        ∃ x, (x ∈ a.pos '' Icc 0 A ∨ x ∈ b.pos '' Icc 0 B) ∧
          ¬ ∃ r, (A + B) / (2 * Real.pi) < r ∧ RollingPair S x (n x) r := by
  sorry

end OMA.S_mo_39617
