import Mathlib

/-!
# Lyapunov exponents for PDEs

Source: https://mathoverflow.net/questions/126556

The question asks how to define and calculate Lyapunov exponents for PDEs, and whether
there are nonlinear PDEs for which they can be computed analytically. This statement
answers the existence question and gives an analytic calculation by linearizing at an
equilibrium and taking the long-time logarithmic growth rate in the spatial sup norm.

Consider the scalar transport equation on the real line
`∂ₜ u + ∂ₓ u = u log u` with positive solution values. For each differentiable positive
initial profile `f`, its unique positive differentiable solution is
`u(t,x) = exp (exp t * log (f (x - t)))`. The constant solution `u = 1` is an
equilibrium, and the derivative of the reaction term there is `1`. The variational
equation is therefore `∂ₜ w + ∂ₓ w = w`. For every bounded, nonzero differentiable
initial perturbation `v`, its solution is `w(t,x) = exp t * v (x - t)`.
This is also the infinitesimal variation of the nonlinear solutions with initial
profiles `exp (ε * v)` at `ε = 0). Translation preserves the sup norm and hence
`‖w(t)‖∞ = exp t * ‖v‖∞`. The Lyapunov exponent at this equilibrium is `1` in
every such direction, with the time limit taken at positive infinity.
-/

namespace OMA.S_mo_126556

/-- The reaction term, used only at positive solution values. -/
noncomputable def reaction (u : ℝ) : ℝ := u * Real.log u

/-- For a differentiable function of time and space, its derivative in direction
`(1, 1)` is the sum of the time and space derivatives. -/
def SolvesTransport (g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  Differentiable ℝ (Function.uncurry u) ∧
    ∀ t x : ℝ, fderiv ℝ (Function.uncurry u) (t, x) (1, 1) = g (u t x)

/-- The solution formula for positive initial profiles. -/
noncomputable def evolution (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.exp (Real.exp t * Real.log (f (x - t)))

/-- The solution formula for perturbations at the equilibrium. -/
noncomputable def tangentEvolution (v : ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.exp t * v (x - t)

/-- Boundedness and the spatial sup norm for real-valued profiles. -/
def BoundedProfile (v : ℝ → ℝ) : Prop :=
  BddAbove (Set.range (fun x => |v x|))

noncomputable def supNorm (v : ℝ → ℝ) : ℝ :=
  sSup (Set.range (fun x => |v x|))

/-- The exponent is the limiting logarithmic growth rate of a bounded,
nonzero infinitesimal perturbation, measured in the spatial sup norm. -/
def HasLyapunovExponent (w : ℝ → ℝ → ℝ) (exponent : ℝ) : Prop :=
  (∀ t, BoundedProfile (w t) ∧ 0 < supNorm (w t)) ∧
    Filter.Tendsto (fun t => Real.log (supNorm (w t) / supNorm (w 0)) / t)
      Filter.atTop (nhds exponent)

theorem main :
    reaction 2 ≠ reaction 1 + reaction 1 ∧
    SolvesTransport reaction (fun _ _ => 1) ∧
    HasDerivAt reaction 1 1 ∧
    (∀ f : ℝ → ℝ, Differentiable ℝ f → (∀ x, 0 < f x) →
      ∀ u : ℝ → ℝ → ℝ,
        (SolvesTransport reaction u ∧ (∀ t x, 0 < u t x) ∧ u 0 = f) ↔
          u = evolution f) ∧
    (∀ v : ℝ → ℝ, Differentiable ℝ v → ∀ w : ℝ → ℝ → ℝ,
      (SolvesTransport (fun z => deriv reaction 1 * z) w ∧ w 0 = v) ↔
        w = tangentEvolution v) ∧
    (∀ (v : ℝ → ℝ) (t x : ℝ),
      HasDerivAt (fun ε => evolution (fun y => Real.exp (ε * v y)) t x)
        (tangentEvolution v t x) 0) ∧
    (∀ v : ℝ → ℝ, Differentiable ℝ v → BoundedProfile v → v ≠ 0 →
      (∀ t, supNorm (tangentEvolution v t) = Real.exp t * supNorm v) ∧
        HasLyapunovExponent (tangentEvolution v) 1) := by
  sorry

end OMA.S_mo_126556
