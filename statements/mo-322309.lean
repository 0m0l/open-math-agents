import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Why singular integrals control PDE regularity
Source: https://mathoverflow.net/questions/322309
For context see Stein, Singular Integrals and Differentiability
Properties of Functions, Chapter III.

Recovering individual second derivatives from Δu requires the
degree-zero multipliers ξᵢξⱼ/|ξ|², i.e. negatives of double Riesz
transforms. They are singular at frequency zero. The first identity
is this relation with denominators cleared, including at the origin.
The second gives the sharp L² Hessian estimate with constant one.
It illustrates how a scalar elliptic equation controls the entire
top derivative array, without solving for u itself.
-/

open MeasureTheory LineDeriv Laplacian
open scoped FourierTransform RealInnerProductSpace
namespace OMA.S_mo_322309

theorem main : ∀ {V I : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Fintype I]
    (b : OrthonormalBasis I ℝ V) (u : SchwartzMap V ℂ),
    (∀ i j (ξ : V), ‖ξ‖^2 • 𝓕 (∂_{b i} (∂_{b j} u)) ξ =
      (⟪ξ,b i⟫ * ⟪ξ,b j⟫) • 𝓕 (Δ u) ξ) ∧
    (∑ i, ∑ j, ∫ x, ‖(∂_{b i} (∂_{b j} u)) x‖^2) = ∫ x, ‖(Δ u) x‖^2 := by
  sorry

end OMA.S_mo_322309
