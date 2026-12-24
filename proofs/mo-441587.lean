import OMAStatements.S_mo_441587
import Mathlib.Analysis.Fourier.Convolution

namespace OMA.S_mo_441587.SolutionHelpers

open MeasureTheory

lemma conv_eq (f g : ℝ → ℂ) :
    OMA.S_mo_441587.conv f g =
      MeasureTheory.convolution f g (ContinuousLinearMap.lsmul ℂ ℂ) volume := by
  ext x
  simp [OMA.S_mo_441587.conv, MeasureTheory.convolution_def]

lemma fourier_eq (f : ℝ → ℂ) (ξ : ℝ) :
    OMA.S_mo_441587.fourier f ξ = FourierTransform.fourier f (-ξ) := by
  rw [OMA.S_mo_441587.fourier, Real.fourier_eq']
  congr 1
  ext x
  simp only [RCLike.inner_apply, conj_trivial, mul_neg, neg_mul, neg_neg, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring_nf

end OMA.S_mo_441587.SolutionHelpers

theorem OMA.solution : type_of% @OMA.S_mo_441587.main := by
  intro f g hf hg ξ
  rw [OMA.S_mo_441587.SolutionHelpers.conv_eq,
    OMA.S_mo_441587.SolutionHelpers.fourier_eq,
    OMA.S_mo_441587.SolutionHelpers.fourier_eq,
    OMA.S_mo_441587.SolutionHelpers.fourier_eq]
  simpa using Real.fourier_smul_convolution_eq hf hg (-ξ)
