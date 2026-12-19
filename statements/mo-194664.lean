import Mathlib

open Set Filter MeasureTheory
open scoped Topology Laplacian ContDiff SchwartzMap ENNReal

namespace OMA.S_mo_194664

/-- Directional derivatives along the coordinate axes of the Euclidean plane ℂ. -/
noncomputable def axisD (v : ℂ) (f : ℂ → ℝ) (x : ℂ) : ℝ := fderiv ℝ f x v

noncomputable def strain12 (u v : ℂ → ℝ) (x : ℂ) : ℝ :=
  (1 / 2) * (axisD Complex.I u x + axisD 1 v x)

instance planeL2Exponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

noncomputable abbrev PlaneL2 := Lp ℂ 2 (volume : Measure ℂ)

/-- The Bessel representative of a real component, complexified for mathlib's Sobolev API. -/
def Bessel4Representative (f : ℂ → ℝ) (b : PlaneL2) : Prop :=
  ∃ raw : PlaneL2, (⇑raw =ᵐ[volume] fun x => (f x : ℂ)) ∧
    TemperedDistribution.besselPotential ℂ ℂ 4 (raw : 𝓢'(ℂ, ℂ)) = (b : 𝓢'(ℂ, ℂ))

def Sobolev4ContinuousOn (u : ℝ → ℂ → ℝ) (J : Set ℝ) : Prop :=
  ∃ b : ℝ → PlaneL2, ContinuousOn b J ∧ ∀ t ∈ J, Bessel4Representative (u t) (b t)

/-- The nonlinear coefficient tensor `μ(S₁₁,S₁₂) δᵢⱼ δₖₗ`. -/
noncomputable def viscosityTensor (μ : ℝ → ℝ → ℝ) (s r : ℝ) (i j k l : Fin 2) : ℝ :=
  if i = j ∧ k = l then μ s r else 0

noncomputable def materialDerivative (u v f : ℝ → ℂ → ℝ) (t : ℝ) (x : ℂ) : ℝ :=
  deriv (fun τ => f τ x) t + u t x * axisD 1 (f t) x + v t x * axisD Complex.I (f t) x

/-- Classical plane Cauchy solution with the velocity continuous in the `H⁴` Bessel norm. -/
structure ClassicalSolution (μ : ℝ → ℝ → ℝ) (T : ℝ) (f₀ g₀ : ℂ → ℝ)
    (u v p : ℝ → ℂ → ℝ) : Prop where
  traceU : u 0 = f₀
  traceV : v 0 = g₀
  sobolevU : Sobolev4ContinuousOn u (Icc 0 T)
  sobolevV : Sobolev4ContinuousOn v (Icc 0 T)
  spatialU : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (u t)
  spatialV : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (v t)
  spatialP : ∀ t ∈ Ioo 0 T, ContDiff ℝ 1 (p t)
  differentiableU : ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun τ => u τ x) t
  differentiableV : ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun τ => v τ x) t
  timeU : ∀ t ∈ Ioo 0 T, Continuous (fun x => deriv (fun τ => u τ x) t)
  timeV : ∀ t ∈ Ioo 0 T, Continuous (fun x => deriv (fun τ => v τ x) t)
  divergence : ∀ t ∈ Ioo 0 T, ∀ x, axisD 1 (u t) x + axisD Complex.I (v t) x = 0
  momentumU : ∀ t ∈ Ioo 0 T, ∀ x, materialDerivative u v u t x + axisD 1 (p t) x =
    μ (axisD 1 (u t) x) (strain12 (u t) (v t) x) * Δ (u t) x
  momentumV : ∀ t ∈ Ioo 0 T, ∀ x, materialDerivative u v v t x + axisD Complex.I (p t) x =
    μ (axisD 1 (u t) x) (strain12 (u t) (v t) x) * Δ (v t) x

/-- The whole-plane local Cauchy existence assertion in MathOverflow 194664 is false
under uniform strong ellipticity alone, already for dimension two and regularity four.
The planar coordinates are the real orthonormal basis `1, Complex.I`. The first two
arguments of `viscosityTensor` are respectively `S₁₁` and `S₁₂`. -/
theorem main :
    ∃ (μ : ℝ → ℝ → ℝ) (f₀ g₀ : ℂ → ℝ),
      (∀ s r, 1 ≤ μ s r ∧ μ s r ≤ 4) ∧
      (∀ s r (ξ η : Fin 2 → ℝ),
        (ξ 0 ^ 2 + ξ 1 ^ 2) * (η 0 ^ 2 + η 1 ^ 2) ≤
          ∑ i, ∑ j, ∑ k, ∑ l, viscosityTensor μ s r i j k l * ξ k * ξ l * η i * η j) ∧
      ContDiff ℝ ∞ f₀ ∧ ContDiff ℝ ∞ g₀ ∧ HasCompactSupport f₀ ∧ HasCompactSupport g₀ ∧
      (∃ b, Bessel4Representative f₀ b) ∧ (∃ b, Bessel4Representative g₀ b) ∧
      (∀ x, axisD 1 f₀ x + axisD Complex.I g₀ x = 0) ∧
      (∀ T > 0, ∀ u v p, ¬ ClassicalSolution μ T f₀ g₀ u v p) := by
  sorry

end OMA.S_mo_194664
