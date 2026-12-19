import Mathlib

/-! # Extended Kalman Filter and its State Transition Matrix
Source: https://mathoverflow.net/questions/353438

For a known constant acceleration, the state update is affine rather than
nonlinear. We determine the update from the continuous-time trajectories and
compute its state Jacobian. The result holds for every acceleration (in
particular a = 2), every initial state, and every time step. States are pairs
(position, velocity); `column` writes them as two-entry column vectors.
-/

namespace OMA.S_mo_353438

noncomputable def trajectory (a : ℝ) (initial : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (initial.1 + initial.2 * t + a * t ^ 2 / 2, initial.2 + a * t)

def column (z : ℝ × ℝ) : Fin 2 → ℝ := ![z.1, z.2]

/-- The unique state update advancing all constant-acceleration trajectories
is the stated affine map, with the stated Jacobian at every state. -/
theorem main : ∀ (a dt : ℝ), ∃! F : ℝ × ℝ → ℝ × ℝ,
    (∀ (z₀ : ℝ × ℝ) (t : ℝ),
      F (trajectory a z₀ t) = trajectory a z₀ (t + dt)) ∧
    (∀ z, column (F z) =
      (!![1, dt; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).mulVec (column z) +
        ![a * dt ^ 2 / 2, a * dt]) ∧
    (∀ z, DifferentiableAt ℝ F z ∧ ∀ δ, column ((fderiv ℝ F z) δ) =
      (!![1, dt; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).mulVec (column δ)) := by
  sorry

end OMA.S_mo_353438
