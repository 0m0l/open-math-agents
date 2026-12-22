import Mathlib

/-!
# A regime without period doubling for the driven damped pendulum

Source: https://mathoverflow.net/questions/369109/rigorous-results-on-chaos-in-a-driven-damped-pendulum
-/

open Filter Set
open scoped Topology

namespace OMA.S_mo_369109

/-- A classical solution on the real lift of the angle, with the same time variable,
damping, and cosine forcing as in the question. -/
def PendulumSolution (q amplitude frequency : ℝ) (angle velocity : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt angle (velocity t) t ∧
    HasDerivAt velocity
      (amplitude * Real.cos (frequency * t) - (1 / q) * velocity t -
        Real.sin (angle t)) t

/-- For positive frequency and damping greater than two in the normalization of the
question, forcing amplitude of absolute value less than one suffices for convergence
to a solution with the forcing period. The shifted angle and angular velocity
converge uniformly throughout a forcing cycle. Further, a trajectory returning on
the phase cylinder after any positive integral number of cycles has zero winding
and already returns after one cycle. -/
theorem main :
    ∀ q amplitude frequency : ℝ,
      0 < q → q < 1 / 2 → |amplitude| < 1 → 0 < frequency →
      ∀ angle velocity : ℝ → ℝ, PendulumSolution q amplitude frequency angle velocity →
        let period := 2 * Real.pi / frequency
        (∃ x v : ℝ → ℝ, PendulumSolution q amplitude frequency x v ∧
          Function.Periodic x period ∧ Function.Periodic v period ∧
          TendstoUniformlyOn (fun (n : ℕ) t =>
            (angle (t + n * period), velocity (t + n * period)))
            (fun t => (x t, v t)) atTop (Icc 0 period)) ∧
        (∀ (m : ℕ) (winding : ℤ), 0 < m →
          (∀ t, angle (t + (m : ℝ) * period) = angle t + winding * (2 * Real.pi)) →
          winding = 0 ∧ Function.Periodic angle period ∧ Function.Periodic velocity period) := by
  sorry

end OMA.S_mo_369109
