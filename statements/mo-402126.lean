import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! [Left to Solve](https://lefttosolve.com/p/mo-402126)
· [MathOverflow 402126](https://mathoverflow.net/questions/402126)
· [Original puzzle](https://puzzling.stackexchange.com/questions/111335/reunite-the-stars)

For N ≥ 2 stars initially at unit distance in equally spaced outward directions,
the conjectured infimum speed of the guardian is N − 1. This specializes to 3
for the original four cardinal directions. Motion is described by integrable
velocity controls so that trajectories remain continuous if the guardian
switches infinitely often before the reunion time. -/

namespace OMA.S_mo_402126

open MeasureTheory

abbrev Plane := ℝ × ℝ

noncomputable def outwardDirection {n : ℕ} (i : Fin n) : Plane :=
  let angle := 2 * Real.pi * (i.val : ℝ) / (n : ℝ)
  (Real.cos angle, Real.sin angle)

noncomputable def starVelocity {n : ℕ} (guardianVelocity : ℝ → Plane)
    (carrying : ℝ → Option (Fin n)) (i : Fin n) (t : ℝ) : Plane :=
  if carrying t = some i then guardianVelocity t else outwardDirection i

noncomputable def guardianPosition (velocity : ℝ → Plane) (t : ℝ) : Plane :=
  ∫ s in (0 : ℝ)..t, velocity s

noncomputable def starPosition {n : ℕ} (guardianVelocity : ℝ → Plane)
    (carrying : ℝ → Option (Fin n)) (i : Fin n) (t : ℝ) : Plane :=
  outwardDirection i + (∫ s in (0 : ℝ)..t, starVelocity guardianVelocity carrying i s)

def canReunite (n : ℕ) (speed : ℝ) : Prop :=
  0 ≤ speed ∧
  ∃ (T : ℝ) (guardianVelocity : ℝ → Plane) (carrying : ℝ → Option (Fin n)),
    0 < T ∧
    IntervalIntegrable guardianVelocity volume 0 T ∧
    (∀ i, IntervalIntegrable (starVelocity guardianVelocity carrying i) volume 0 T) ∧
    (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      (guardianVelocity t).1^2 + (guardianVelocity t).2^2 = speed^2) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ i, carrying t = some i →
      starPosition guardianVelocity carrying i t = guardianPosition guardianVelocity t) ∧
    ∃ meetingPoint : Plane, ∀ i, starPosition guardianVelocity carrying i T = meetingPoint

theorem main :
    ∀ n : ℕ, 2 ≤ n → IsGLB { speed : ℝ | canReunite n speed } ((n : ℝ) - 1) := by
  sorry

end OMA.S_mo_402126
