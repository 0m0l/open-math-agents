import Mathlib

/-! # Section of the spinor bundle over S¹ that extend to sections over D²
Source: https://mathoverflow.net/questions/284469

Use the holomorphic half-canonical spinor line on the disk, with frame
`(dz)^(1/2)`. Parametrize the connected boundary spin cover by `t` modulo
`4π`, with base point `exp (it)`. In the convention of the question the
boundary coordinate is antiperiodic, and its map into the disk frame is
`(exp (it), exp (-it/2) * f(t))`. This is the rotating spin-frame
identification (up to a constant unit from the initial choice of frame).
Thus a disk section in this model is a complex-valued coefficient function,
and agreement with the boundary section uses this factor, not equality of
the coefficients in the two different frames.
-/
namespace OMA.S_mo_284469

noncomputable def base (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)
noncomputable def halfFrame (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I / 2)
noncomputable def mode (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (((n : ℂ) + 1 / 2) * (t : ℂ) * Complex.I)

/-- Every finite linear combination of the nonnegative half-integer modes
extends to a holomorphic spinor on the disk, continuously to its boundary. -/
theorem main : ∀ (f : ℝ → ℂ),
    (∀ t : ℝ, f (t + 2 * Real.pi) = -f t) →
    (∃ (s : Finset ℕ) (a : ℕ → ℂ), ∀ t, f t = ∑ n ∈ s, a n * mode n t) →
    ∃ F : ℂ → ℂ, ContinuousOn F (Metric.closedBall 0 1) ∧
      DifferentiableOn ℂ F (Metric.ball 0 1) ∧
      ∀ t : ℝ, F (base t) = (halfFrame t)⁻¹ * f t := by sorry

end OMA.S_mo_284469
