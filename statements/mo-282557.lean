import Mathlib

/-! # Relation between controllability and stability of PDE
https://mathoverflow.net/questions/282557

Use the characteristic solutions of `u_t + u_x = a*u + b*f` on the unit circle.
States are continuous periodic profiles, and controls are jointly continuous distributed forcings.
We use the uniform topology. The damped system with ineffective actuator is exponentially
stable but neither approximately nor null controllable. The undamped system with distributed
actuation is exactly controllable but not even strongly stable.
-/
namespace OMA.S_mo_282557
abbrev X := AddCircle (1 : ℝ)
abbrev State := C(X, ℝ)
abbrev Input := C(ℝ × X, ℝ)
noncomputable def sol (a b : ℝ) (u : State) (f : Input) (t : ℝ) (x : X) : ℝ :=
  Real.exp (a*t) * u (x - (t : X)) + ∫ s in (0 : ℝ)..t, Real.exp (a*(t-s)) * b * f (s, x - ((t-s : ℝ) : X))

theorem main :
    ((∀ (u : State) (t : ℝ), 0 ≤ t → ∀ x, |sol (-1) 0 u 0 t x| ≤ Real.exp (-t) * ‖u‖) ∧
    (∀ T : ℝ, 0 < T → ¬ ∀ (v : State) (ε : ℝ), 0 < ε → ∃ f : Input, ∀ x, |sol (-1) 0 0 f T x - v x| < ε) ∧
    (∀ T : ℝ, 0 < T → ¬ ∀ u : State, ∃ f : Input, ∀ x, sol (-1) 0 u f T x = 0)) ∧
    ((∀ T : ℝ, 0 < T → ∀ u v : State, ∃ f : Input, ∀ x, sol 0 1 u f T x = v x) ∧
    ¬ ∀ u : State, Filter.Tendsto (fun t => sol 0 1 u 0 t 0) Filter.atTop (nhds 0)) := by sorry
end OMA.S_mo_282557
