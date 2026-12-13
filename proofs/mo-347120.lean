import OMAStatements.S_mo_347120
import Mathlib

namespace OMA.Aux347120

open MeasureTheory

theorem bound {X : Type} {m : MeasurableSpace X} (μ : Measure X) (f : X → ℝ) (C : ℝ)
    (hfb : ∀ᵐ y ∂μ, ‖f y‖ ≤ C) (g : Lp ℝ 1 μ) :
    ‖∫ y, g y * f y ∂μ‖ ≤ C * ‖g‖ := by
  have hgi : Integrable (fun y => ‖g y‖ * C) μ := (L1.integrable_coeFn g).norm.mul_const C
  have h1 : ‖∫ y, g y * f y ∂μ‖ ≤ ∫ y, ‖g y‖ * C ∂μ := by
    apply norm_integral_le_of_norm_le hgi
    filter_upwards [hfb] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  rw [integral_mul_const, ← L1.norm_eq_integral_norm] at h1
  rw [mul_comm C ‖g‖]
  exact h1

theorem diff {X : Type} {m : MeasurableSpace X} (μ : Measure X) (f : X → ℝ) (C : ℝ)
    (hf : AEStronglyMeasurable f μ) (hfb : ∀ᵐ y ∂μ, ‖f y‖ ≤ C) (g g' : Lp ℝ 1 μ) :
    (∫ y, g y * f y ∂μ) - ∫ y, g' y * f y ∂μ = ∫ y, (g - g') y * f y ∂μ := by
  have i1 : Integrable (fun y => g y * f y) μ := (L1.integrable_coeFn g).mul_bdd hf hfb
  have i2 : Integrable (fun y => g' y * f y) μ := (L1.integrable_coeFn g').mul_bdd hf hfb
  rw [← integral_sub i1 i2]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub g g'] with y hy
  rw [hy, Pi.sub_apply, sub_mul]

end OMA.Aux347120

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_347120.main := by
  intro X _ _ μ K M hK f C hC hf hfb T
  have hLip : LipschitzWith ⟨C, hC⟩ (fun g : Lp ℝ 1 μ => ∫ y, g y * f y ∂μ) := by
    apply LipschitzWith.of_dist_le_mul
    intro g g'
    show |(∫ y, g y * f y ∂μ) - ∫ y, g' y * f y ∂μ| ≤ C * dist g g'
    rw [OMA.Aux347120.diff μ f C hf hfb, dist_eq_norm, ← Real.norm_eq_abs]
    exact OMA.Aux347120.bound μ f C hfb (g - g')
  have hL0 : (∫ y, (0 : Lp ℝ 1 μ) y * f y ∂μ) = 0 := by
    have h := OMA.Aux347120.bound μ f C hfb 0
    rw [norm_zero, mul_zero] at h
    exact norm_le_zero_iff.mp h
  have hT0 : Tendsto (fun g : Lp ℝ 1 μ => ∫ y, g y * f y ∂μ) (𝓝 0) (𝓝 0) := by
    simpa only [hL0] using hLip.continuous.tendsto 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    calc ‖T x‖ ≤ C * ‖K x‖ := OMA.Aux347120.bound μ f C hfb (K x)
      _ ≤ C * M := mul_le_mul_of_nonneg_left (hK x) hC
      _ = M * C := mul_comm _ _
  · intro hc
    exact hLip.continuous.comp hc
  · intro hc
    exact hLip.uniformContinuous.comp hc
  · intro ht
    exact hT0.comp ht
