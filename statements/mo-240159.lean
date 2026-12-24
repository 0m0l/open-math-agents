import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Local Hilbert coordinates for Sobolev holomorphic maps
Source: https://mathoverflow.net/questions/240159

We answer the explicit local request in the final paragraph. Use a
smooth exponential chart about f₀ on the space of Hˢ maps and trivialize
the target bundle of the Cauchy–Riemann section by parallel transport.
E is Hˢ sections of f₀*TV, F is Hˢ⁻¹ forms. Use real Hilbert structures.
The linearization D at a holomorphic map is complex linear, so its
closed kernel carries the usual complex Hilbert structure as well.

Analytic inputs in these coordinates (bounded Lipschitz Q in the plane,
s > 3, no boundary condition):
* The section f is strictly differentiable by Sobolev embedding and
  multiplication. Its local zero set is exactly the maps in question.
* In a frame D = ∂bar + A with A in Hˢ⁻¹. One may extend f₀ to a
  neighborhood using Sobolev extension and a tubular retraction, then
  choose a frame there (complex bundles on an open plane domain are
  trivial, approximate a continuous frame and project). For P use
  extension followed by the Cauchy transform and restriction. It gains
  one derivative on bounded sets. DP = I + AP has closed range of
  finite codimension by compact embedding and Fredholm theory.
* The adjoint uniqueness input is the vanishing of the annihilator.
  Indeed a functional annihilating D extends by duality of restriction
  to a distribution supported on the compact closure and satisfying
  the adjoint equation across the boundary. Elliptic regularity
  bootstraps from H¹⁻ˢ to L² using Hˢ⁻¹ multiplication, then to H¹.
  Unique continuation for the planar Cauchy–Riemann system with
  bounded zero order term gives zero, since the solution vanishes
  outside the closure.

We deduce surjectivity, complement the kernel by orthogonal projection,
and construct an actual homeomorphism of a relative neighborhood onto
an open set in that kernel. This does not claim holomorphic transitions
for the smooth exponential charts.
-/

open scoped RealInnerProductSpace
namespace OMA.S_mo_240159

theorem main : ∀ {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (f : E → F) (D : E →L[ℝ] F) (P : F →L[ℝ] E)
    [FiniteDimensional ℝ (F ⧸ (D.comp P).range)],
    f 0 = 0 → HasStrictFDerivAt f D 0 →
    IsClosed ((D.comp P).range : Set F) →
    (∀ y : F, (∀ x, ⟪D x, y⟫ = 0) → y = 0) →
    D.range = ⊤ ∧ ∃ (U : Set E) (V : Set D.ker),
      IsOpen U ∧ 0 ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧
        Nonempty ({x : E // x ∈ U ∧ f x = 0} ≃ₜ ↥V) := by
  sorry

end OMA.S_mo_240159
