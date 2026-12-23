import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Equiv

namespace OMA.S_mo_389782

/-- The space of `C¹` immersed circles in the plane `ℂ ≃ ℝ²`, represented as
`1`-periodic pairs `(γ, γ')` in `C(ℝ, ℂ) × C(ℝ, ℂ)` with `γ'` nowhere vanishing,
equipped with the `C¹` (product compact-open) topology. -/
def ImmersedCircles : Set (C(ℝ, ℂ) × C(ℝ, ℂ)) :=
  { p | (∀ t : ℝ, p.1 (t + 1) = p.1 t) ∧
        (∀ t : ℝ, HasDerivAt p.1 (p.2 t) t) ∧
        (∀ t : ℝ, p.2 t ≠ 0) }

/-- An immersed circle `p = (γ, γ')` has Whitney turning number `n : ℤ` if its
tangent vector admits a continuous real argument lift whose value increases by
`2πn` over one period. -/
def HasTurningNumber (p : C(ℝ, ℂ) × C(ℝ, ℂ)) (n : ℤ) : Prop :=
  ∃ θ : ℝ → ℝ, Continuous θ ∧
    (∀ t : ℝ, p.2 t = (‖p.2 t‖ : ℂ) * Complex.exp (θ t * Complex.I)) ∧
    θ 1 - θ 0 = 2 * Real.pi * n

/-- The subspace of `C¹` immersed circles in the plane with Whitney turning number `n : ℤ`. -/
abbrev ImmersedCirclesComponent (n : ℤ) : Type :=
  { p : C(ℝ, ℂ) × C(ℝ, ℂ) // p ∈ ImmersedCircles ∧ HasTurningNumber p n }

/-- For every Whitney turning number `n : ℤ`, the corresponding component of the space
of `C¹` immersed circles in the plane is homotopy equivalent to the circle `S¹`. -/
theorem main :
    ∀ n : ℤ, Nonempty (ContinuousMap.HomotopyEquiv (ImmersedCirclesComponent n) Circle) := by
  sorry

end OMA.S_mo_389782
