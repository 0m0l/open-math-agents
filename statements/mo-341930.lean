import Mathlib

/-!
# Differential of the Rabinowitz Action Functional

MathOverflow question by TheGeekGreek.
https://mathoverflow.net/questions/341930

The derivative of the pulled-back one-form, integrated around the loop, equals
the integral of the Lie derivative along the loop. The last paragraph asks for
this equality when the variation field is defined only along the loop. The
asker proposes Cartan’s formula in comment 854541, and Tobias Diez explains
in comment 854549 that its exact term is differentiated on the source circle.
Accordingly the coefficient on the right is dα(X, γ̇) plus the time derivative
of α(X) along γ. The contraction inserts X in the first slot, as in that formula.
https://mathoverflow.net/questions/341930#comment854549_341930

The phrase exact Hamiltonian system supplies a smooth finite-dimensional
real manifold without boundary, a smooth one-form α with nondegenerate
exterior derivative, and a smooth real Hamiltonian. Smoothness of α is
expressed by smoothness of its evaluation on the tangent bundle. The
exterior derivative uses the usual antisymmetrized derivative of the
coordinate coefficients in a chart at the evaluation point.

The integral over S¹ with loop variable t uses the positively oriented
coordinate on ℝ/ℤ, so a pullback is represented by its dt coefficient and
integrated from 0 to 1. The question says to pick a variation and gives
the exponential variation as an example. Here Γ is any jointly smooth
variation near parameter zero, periodic of period one in t. Its zero
slice is γ and its parameter velocity at zero is the field X along γ.

Not stated here: the Hamiltonian and multiplier terms of the full action
differential, since the last paragraph asks specifically about the pullback term.

Numerical controls on ℝ² with α = x dy compared centered parameter differences
with the Cartan integrand, using step 10⁻⁵ and 10000 midpoint samples. For
Γ(s,t) = (1+s)(cos(2πt), sin(2πt)) both integrals agreed with 2π within 3×10⁻¹².
For Γ(s,t) = (1,s cos(2πt)) both integrals were within 2×10⁻¹⁸ of zero,
and the sampled coefficients agreed within 9×10⁻¹⁶.
-/

namespace OMA.S_mo_341930

open scoped Manifold ContDiff

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

abbrev OneForm :=
  (p : M) → TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ

/-- The exterior derivative of a one-form, evaluated on two tangent vectors. -/
noncomputable def exteriorDerivative (α : OneForm (E := E) (M := M)) (p : M)
    (u v : TangentSpace 𝓘(ℝ, E) p) : ℝ :=
  let chart := chartAt E p
  let coeff (z : E) : E →L[ℝ] ℝ :=
    (α (chart.symm z)).comp
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun w : E => chart.symm w) z).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
  let derivative := fderiv ℝ coeff (chart p)
  let chartDerivative := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun q : M => chart q) p
  let a := NormedSpace.fromTangentSpace (𝕜 := ℝ) (chart p) (chartDerivative u)
  let b := NormedSpace.fromTangentSpace (𝕜 := ℝ) (chart p) (chartDerivative v)
  derivative a b - derivative b a

/-- The velocity of a curve at time t. -/
noncomputable def velocity (c : ℝ → M) (t : ℝ) : TangentSpace 𝓘(ℝ, E) (c t) :=
  mfderiv 𝓘(ℝ) 𝓘(ℝ, E) c t (1 : ℝ)

theorem main :
    ∀ [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M]
    [IsManifold 𝓘(ℝ, E) ∞ M]
    (α : OneForm (E := E) (M := M))
    (hα : ContMDiff (𝓘(ℝ, E).tangent) 𝓘(ℝ) ∞
      (fun p : TangentBundle 𝓘(ℝ, E) M => α p.1 p.2))
    (hω : ∀ (p : M) (u : TangentSpace 𝓘(ℝ, E) p),
      (∀ v : TangentSpace 𝓘(ℝ, E) p, exteriorDerivative α p u v = 0) → u = 0)
    (H : M → ℝ) (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ H)
    (Γ : ℝ × ℝ → M) (δ : ℝ) (hδ : 0 < δ)
    (hΓ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ Γ
      (Metric.ball (0 : ℝ) δ ×ˢ (Set.univ : Set ℝ)))
    (hperiodic : ∀ s ∈ Metric.ball (0 : ℝ) δ,
      Function.Periodic (fun t => Γ (s, t)) 1),
    let γ : ℝ → M := fun t => Γ (0, t)
    let X : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (γ t) :=
      fun t => velocity (fun s => Γ (s, t)) 0
    (∫ t in (0 : ℝ)..1,
      deriv (fun s => α (Γ (s, t)) (velocity (fun r => Γ (s, r)) t)) 0) =
    ∫ t in (0 : ℝ)..1,
      exteriorDerivative α (γ t) (X t) (velocity γ t) +
        deriv (fun r => α (γ r) (X r)) t := by
  sorry

end OMA.S_mo_341930
