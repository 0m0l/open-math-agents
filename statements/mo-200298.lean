import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-!
# Geodesic regression, the gradient calculation and constrained variations

Source: AB_IM, https://mathoverflow.net/questions/200298 (CC BY-SA).
Credit: @NotAnonymous33

The question asks for the calculation between pp. 78 and 79 of
P. Thomas Fletcher, Geodesic Regression on Riemannian Manifolds,
https://www-sop.inria.fr/asclepios/events/MFCA11/Proceedings/MFCA11_Proceedings.pdf
and for a constrained version. We take as inputs the two differential
ingredients on p. 78, before the sum, chain rule and adjoints.

Use orthonormal frames at p and at each prediction qᵢ = Exp(p,tᵢv).
All charts are centered at the current values. The base variation is u,
the velocity variation w uses parallel transport as in the paper.
eᵢ(u,k) is Exp in the chart at qᵢ with base varied by u and argument
varied from tᵢv by k. Thus k = tᵢw. The two restrictions of its
derivative are precisely the two endpoint Jacobi maps on p. 79.
sqᵢ is distance squared to yᵢ in the prediction chart. Its gradient at
zero is -2rᵢ, rᵢ = Log at qᵢ of yᵢ, where the distance formula holds
(away from the cut locus). The calculation applies to arbitrary local
maps with those differentials, in particular all such geodesic models.

No particular constraint is specified in the question. Allow any
differentiable joint parametrization (a,b) of allowed increments, and
arbitrary further restrictions S on its parameters. Besides the
adjoint formula we give the tangent cone condition for constrained
minima, and a strict descent step for unconstrained local parameters.
-/

namespace OMA.S_mo_200298

open Filter Topology ContinuousLinearMap
open scoped RealInnerProductSpace
noncomputable section

variable {ι E F : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

def energy [Fintype ι] (t : ι → ℝ) (e : ι → E × E → E) (sq : ι → E → ℝ)
    (u w : E) : ℝ :=
  ∑ i, (1/2 : ℝ) * sq i (e i (u, t i • w))

def baseGrad [Fintype ι] (J : ι → E × E →L[ℝ] E) (r : ι → E) : E :=
  -∑ i, adjoint (J i ∘L inl ℝ E E) (r i)

def velGrad [Fintype ι] (t : ι → ℝ) (J : ι → E × E →L[ℝ] E) (r : ι → E) : E :=
  -∑ i, t i • adjoint (J i ∘L inr ℝ E E) (r i)

theorem main : ∀ {ι E F : Type} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (t : ι → ℝ) (e : ι → E × E → E) (sq : ι → E → ℝ)
    (J : ι → E × E →L[ℝ] E) (r : ι → E),
    (∀ i, e i 0 = 0) → (∀ i, HasFDerivAt (e i) (J i) 0) →
    (∀ i, HasGradientAt (sq i) ((-2 : ℝ) • r i) 0) →
    let G := baseGrad J r
    let V := velGrad t J r
    HasGradientAt (fun u => energy t e sq u 0) G 0 ∧
    HasGradientAt (fun w => energy t e sq 0 w) V 0 ∧
    ∀ (a b : F → E) (A B : F →L[ℝ] E), a 0 = 0 → b 0 = 0 →
      HasFDerivAt a A 0 → HasFDerivAt b B 0 →
      let L := fun z => energy t e sq (a z) (b z)
      let g := adjoint A G + adjoint B V
      HasGradientAt L g 0 ∧
      (∀ S : Set F, IsLocalMinOn L S 0 → ∀ h ∈ posTangentConeAt S 0, 0 ≤ ⟪g, h⟫) ∧
      (IsLocalMin L 0 → g = 0) ∧
      (g ≠ 0 → ∀ᶠ s : ℝ in 𝓝[>] 0, L (s • -g) < L 0) := by
  sorry

end
end OMA.S_mo_200298
