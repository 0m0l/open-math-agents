import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Basic

/-!
MO 130696. The displayed bracket does not descend to tensor-valued forms.
This is a local obstruction, already in bidegrees (0,1) and (0,0) on a
complex elliptic curve. Use a translation chart z, with ∂ = ∂/∂z. The
coefficient of a d̄z ⊗ f∂ is af. Pairing with the closed initial field ∂,
the displayed rule gives −a f' since [f∂,∂] = −f'∂.

Even the constant Beltrami tensor t d̄z ⊗ ∂ (a deformation for small t,
given by z ↦ z + t conjugate(z)) has two presentations: 1 times t, or
1 times z plus (t−z) times 1. Both sums have coefficient t on the
entire chart. We check the incompatible answers at the origin. The
quantifier below only tests holomorphic coefficients; these are smooth.
This prevents the proposed equation as written from being intrinsic.
A bracket containing derivatives of the form coefficients is a different rule.
-/

namespace OMA.S_mo_130696

def tensorCoeff (a f b g : ℂ → ℂ) := fun z => a z * f z + b z * g z

theorem main : ∀ t : ℂ,
  ¬ ∃ B : (ℂ → ℂ) → ℂ, ∀ a f b g : ℂ → ℂ,
    Differentiable ℂ a → Differentiable ℂ f → Differentiable ℂ b → Differentiable ℂ g →
    tensorCoeff a f b g = (fun _ => t) →
    B (tensorCoeff a f b g) = -(a 0 * deriv f 0) - b 0 * deriv g 0 := by
  sorry

end OMA.S_mo_130696
