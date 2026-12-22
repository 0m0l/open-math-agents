import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Dirichlet minimizers can leave the tube between arbitrarily close loops

Source: https://mathoverflow.net/questions/148938

This addresses the tube-confinement question on the flat unit cylinder with
target the Euclidean plane. The boundary loops are distinct concentric circles.
The assertion uses squared Euclidean distances and unnormalized Dirichlet energy.
-/

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace OMA.S_mo_148938
def integral (L : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..L, f (t,x)


def period : ℝ := 2 * Real.pi

/-- A scalar variation with continuous first partial derivatives, zero boundary
values and matching values at the angular seam. Every smooth variation on the
cylinder gives these data, using smooth coordinate extensions in time. -/
structure Perturbation where
  val : ℝ × ℝ → ℝ
  time : ℝ × ℝ → ℝ
  angle : ℝ × ℝ → ℝ
  continuous_val : Continuous val
  continuous_time : Continuous time
  continuous_angle : Continuous angle
  time_deriv : ∀ t x, HasDerivAt (fun s => val (s,x)) (time (t,x)) t
  angle_deriv : ∀ t x, HasDerivAt (fun y => val (t,y)) (angle (t,x)) x
  zero_initial : ∀ x, val (0,x) = 0
  zero_final : ∀ x, val (1,x) = 0
  periodic : ∀ t, val (t,period) = val (t,0)

def radius (η t : ℝ) : ℝ :=
  ((1 + η / 2) / Real.cosh (1 / 2)) * Real.cosh (t - 1 / 2) +
    ((η / 2) / Real.sinh (1 / 2)) * Real.sinh (t - 1 / 2)

def speed (η t : ℝ) : ℝ :=
  ((1 + η / 2) / Real.cosh (1 / 2)) * Real.sinh (t - 1 / 2) +
    ((η / 2) / Real.sinh (1 / 2)) * Real.cosh (t - 1 / 2)


/-- Dirichlet energy after adding the two scalar variations. The four arguments
are their time and angular partial derivatives, in coordinate order. -/
def dirichlet (η : ℝ) (U V : ℝ × ℝ → ℝ) (U' V' : ℝ × ℝ → ℝ) : ℝ :=
  integral period (fun z => (speed η z.1 * Real.cos z.2 + U z) ^ 2 +
    (-radius η z.1 * Real.sin z.2 + V z) ^ 2) +
  integral period (fun z => (speed η z.1 * Real.sin z.2 + U' z) ^ 2 +
    (radius η z.1 * Real.cos z.2 + V' z) ^ 2)

def map (η t x : ℝ) : ℝ × ℝ :=
  (radius η t * Real.cos x, radius η t * Real.sin x)

def distanceSq (u v : ℝ × ℝ) : ℝ := (u.1 - v.1)^2 + (u.2 - v.2)^2

/-- Pointwise boundary closeness does not imply confinement in the tube around
the initial boundary loop, even for these smooth planar boundary data. -/
theorem main :
    ∃ δ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < δ →
      ∃ η > (0 : ℝ),
        radius η 0 = 1 ∧ radius η 1 = 1 + η ∧
        (∀ x, distanceSq (map η 0 x) (map η 1 x) < ε^2) ∧
        (∀ U V : Perturbation, dirichlet η 0 0 0 0 ≤
          dirichlet η U.time U.angle V.time V.angle) ∧
        (∀ x, ε^2 < distanceSq (map η (1/2) 0) (map η 0 x)) := by
  sorry

end OMA.S_mo_148938
