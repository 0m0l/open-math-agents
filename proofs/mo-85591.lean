import OMAStatements.S_mo_85591
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

open MeasureTheory OMA.S_mo_85591

theorem OMA.solution : type_of% @OMA.S_mo_85591.main := by
  intro X _ μ ρ h_ae h_congr
  have h_pos : ∀ f : BoundedMeasurable X, (∀ᵐ x ∂μ, 0 ≤ (f : X → ℝ) x) →
      ∀ x, 0 ≤ (ρ f : X → ℝ) x := by
    intro f hf x
    obtain ⟨hf_meas, C, hC⟩ := f.2
    let g_fun : X → ℝ := fun y => Real.sqrt (max ((f : X → ℝ) y) 0)
    have hg_mem : g_fun ∈ BoundedMeasurable X := by
      refine ⟨(hf_meas.max measurable_const).sqrt, Real.sqrt (max C 0), fun y => ?_⟩
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (max_le_max ((le_abs_self _).trans (hC y)) le_rfl)
    let g : BoundedMeasurable X := ⟨g_fun, hg_mem⟩
    have hfg : (f : X → ℝ) =ᵐ[μ] ((g * g : BoundedMeasurable X) : X → ℝ) := by
      filter_upwards [hf] with y hy
      change (f : X → ℝ) y = Real.sqrt (max ((f : X → ℝ) y) 0) * Real.sqrt (max ((f : X → ℝ) y) 0)
      rw [max_eq_left hy, Real.mul_self_sqrt hy]
    have hρ : ρ f = ρ g * ρ g := by
      rw [h_congr f (g * g) hfg, map_mul]
    rw [hρ]
    exact mul_self_nonneg ((ρ g : X → ℝ) x)
  have h_mono : ∀ f g : BoundedMeasurable X,
      (∀ᵐ x ∂μ, (f : X → ℝ) x ≤ (g : X → ℝ) x) →
      ∀ x, (ρ f : X → ℝ) x ≤ (ρ g : X → ℝ) x := by
    intro f g hfg x
    have hsub : ∀ᵐ y ∂μ, 0 ≤ ((g - f : BoundedMeasurable X) : X → ℝ) y := by
      filter_upwards [hfg] with y hy
      exact sub_nonneg.mpr hy
    have h0 := h_pos (g - f) hsub x
    rw [map_sub] at h0
    exact sub_nonneg.mp h0
  refine ⟨?_, h_pos, h_mono, ?_⟩
  · intro f
    exact h_congr (ρ f) f (h_ae f)
  · intro f c hfc x
    let kc : BoundedMeasurable X := algebraMap ℝ (BoundedMeasurable X) c
    have hle := h_mono f kc hfc x
    have hρc : ρ kc = kc := AlgHom.commutes ρ c
    rw [hρc] at hle
    exact hle
