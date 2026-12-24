import Mathlib

open MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section

namespace OMA.S_mo_179654

namespace Parabolic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A pointwise interior maximum of a representative, or its intrinsic version:
the essential supremum on every open neighborhood is the global essential supremum. -/
def InteriorMax (μ : Measure (ℝ × E)) (Q : Set (ℝ × E)) (u : ℝ × E → ℝ) : Prop :=
  ∃ z ∈ Q, ∃ M : ℝ,
    (u z = M ∧ ∀ w ∈ Q, u w ≤ M) ∨
    ((∀ᵐ w ∂μ.restrict Q, u w ≤ M) ∧
      ∀ V : Set (ℝ × E), IsOpen V → z ∈ V → ∀ a < M,
        μ (Q ∩ V ∩ {w | a < u w}) ≠ 0)

/-- Energy formulation of u_t - div(A grad u) + b · grad u + c u = f ≤ 0.
G is the spatial weak gradient. The L² fields A G and f - b · G - c u
represent the time derivative in L²(H⁻¹) by divergence plus an L² function.
Use separated compactly supported smooth tests, integrating in time first. -/
def WeakSubsolution (ν : Measure E) (Ω : Set E) (T : ℝ)
    (A : ℝ × E → E →L[ℝ] E) (b : ℝ × E → E) (c f u : ℝ × E → ℝ) : Prop :=
  let I := Ioo 0 T
  let μ := ((volume : Measure ℝ).prod ν).restrict (I ×ˢ Ω)
  MemLp A ⊤ μ ∧ MemLp b ⊤ μ ∧ MemLp c ⊤ μ ∧
  (∃ ell : ℝ, 0 < ell ∧ ∀ᵐ z ∂μ, ∀ v : E, ell * ‖v‖ ^ 2 ≤ ⟪A z v, v⟫) ∧
  MemLp f 2 μ ∧ (∀ᵐ z ∂μ, f z ≤ 0) ∧ MemLp u 2 μ ∧
  ∃ G : ℝ × E → E, MemLp G 2 μ ∧
    (∀ᵐ t ∂volume.restrict I, ∀ q : E → ℝ, ContDiff ℝ ⊤ q → HasCompactSupport q →
      tsupport q ⊆ Ω → ∀ v : E,
      (∫ x in Ω, u (t,x) * fderiv ℝ q x v ∂ν) =
        -(∫ x in Ω, ⟪G (t,x), v⟫ * q x ∂ν)) ∧
    ∀ p : ℝ → ℝ, ContDiff ℝ ⊤ p → HasCompactSupport p → tsupport p ⊆ I →
    ∀ q : E → ℝ, ContDiff ℝ ⊤ q → HasCompactSupport q → tsupport q ⊆ Ω →
    (∫ x in Ω, (∫ t in I, u (t,x) * deriv p t) * q x ∂ν) =
    -(∫ x in Ω, (∫ t in I, ((f (t,x) - ⟪b (t,x), G (t,x)⟫ - c (t,x) * u (t,x)) * q x -
       fderiv ℝ q x (A (t,x) (G (t,x)))) * p t) ∂ν)

end Parabolic

/-- The proposed conclusion is constancy on the whole cylinder, including
times later than the interior maximum. No boundary data are prescribed. -/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [Measure.IsAddHaarMeasure ν]
    (Ω : Set E), IsOpen Ω → IsConnected Ω → ∀ T : ℝ, 0 < T →
    ∀ (A : ℝ × E → E →L[ℝ] E) (b : ℝ × E → E) (c f u : ℝ × E → ℝ),
    Parabolic.WeakSubsolution ν Ω T A b c f u →
    Parabolic.InteriorMax ((volume : Measure ℝ).prod ν) (Ioo 0 T ×ˢ Ω) u →
    ∃ k : ℝ, ∀ᵐ z ∂((volume : Measure ℝ).prod ν).restrict (Ioo 0 T ×ˢ Ω), u z = k := by sorry

end OMA.S_mo_179654
