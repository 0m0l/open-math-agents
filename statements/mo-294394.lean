import Mathlib

/-!
# A modified Heisenberg uncertainty relation

Source: https://mathoverflow.net/questions/294394

The question asks for the sharp lower bound of π times the product of the
normalized first absolute position and momentum moments. We use the nonzero
complex Schwartz functions on ℝ, the class suggested by the question. Momentum
p uses the kernel exp(-ipx), as in the question's quadratic Heisenberg comparison.
Mathlib's transform uses exp(-2πiξx), so p = 2πξ. The Jacobian and any constant
factor in the Fourier transform cancel in the normalized momentum moment.

The exact sharp bound is πg²/4, where g is the bottom of the quadratic form of
|Q| + |P| on unit Schwartz functions. We specify that bottom by the infimum
of the sum of the two normalized moments. This is the α = β = 1 ground-energy
formula of Busch, Lahti and Werner, Proposition 12
(https://arxiv.org/abs/1312.4392). The sharp bound is expressed as a greatest
lower bound on the Schwartz class.
-/

namespace OMA.S_mo_294394

open MeasureTheory
open scoped FourierTransform

noncomputable def moment (k : ℕ) (f : SchwartzMap ℝ ℂ) : ℝ :=
  ∫ x : ℝ, |x| ^ k * ‖f x‖ ^ 2

noncomputable def position (f : SchwartzMap ℝ ℂ) : ℝ :=
  moment 1 f / moment 0 f

noncomputable def momentum (f : SchwartzMap ℝ ℂ) : ℝ :=
  (2 * Real.pi) * position (𝓕 f)

noncomputable def uncertainty (f : SchwartzMap ℝ ℂ) : ℝ :=
  Real.pi * (position f * momentum f)

noncomputable def groundEnergy : ℝ :=
  sInf {e | ∃ f : SchwartzMap ℝ ℂ, f ≠ 0 ∧ position f + momentum f = e}

theorem main :
    IsGLB {u | ∃ f : SchwartzMap ℝ ℂ, f ≠ 0 ∧ uncertainty f = u}
      (Real.pi * groundEnergy ^ 2 / 4) := by
  sorry

end OMA.S_mo_294394
