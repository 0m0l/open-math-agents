import OMAStatements.S_mo_441587
import Mathlib.Analysis.Fourier.Convolution

open OMA.S_mo_441587
open MeasureTheory
open scoped FourierTransform Convolution

namespace OMA.P_mo_441587

lemma fourier_eq (f : ℝ → ℂ) (ξ : ℝ) : S_mo_441587.fourier f ξ = 𝓕 f (-ξ) := by
  rw [S_mo_441587.fourier, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul]
  congr 2
  push_cast
  ring

end OMA.P_mo_441587

theorem OMA.solution : type_of% @OMA.S_mo_441587.main := by
  intro f g hf hg ξ
  simp only [OMA.P_mo_441587.fourier_eq]
  change 𝓕 (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) (-ξ) = _
  exact Real.fourier_mul_convolution_eq hf hg (-ξ)
