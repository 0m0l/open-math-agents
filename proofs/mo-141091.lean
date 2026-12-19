import OMAStatements.S_mo_141091
import Mathlib

/-!
Since `‖f x‖ = 1` a.e., `(f x)⁻¹ = conj (f x)` a.e. Then the Fourier coefficients of `f⁻¹` are
`conj (f̂ (-n))` (using `fourier_neg` and `integral_conj`), so the weighted sum is a reindexing by
`n ↦ -n`. The remaining parts are termwise comparisons with the summable weighted sums, and the last
identity holds termwise since `conj c * (I n c) = I n ‖c‖²`.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_141091.main := by
  intro f hf hnorm
  obtain ⟨hmem, hsum⟩ := hf
  have hae : (fun x => (f x)⁻¹) =ᵐ[OMA.S_mo_141091.haar] (fun x => (starRingEnd ℂ) (f x)) := by
    filter_upwards [hnorm] with x hx
    exact Complex.inv_eq_conj hx
  have hcoef : ∀ n : ℤ, fourierCoeff (fun x => (f x)⁻¹) n
      = (starRingEnd ℂ) (fourierCoeff f (-n)) := by
    intro n
    unfold fourierCoeff
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    simp only [smul_eq_mul, map_mul, neg_neg, hx]
    rw [fourier_neg]
  have hw : ∀ n : ℤ, 0 < OMA.S_mo_141091.weight n := by
    intro n
    unfold OMA.S_mo_141091.weight
    positivity
  have hst : MemLp (fun x => (starRingEnd ℂ) (f x)) 2 OMA.S_mo_141091.haar := hmem.star
  refine ⟨hae, ⟨hst.ae_eq hae.symm, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have h1 := (Equiv.neg ℤ).summable_iff.mpr hsum
    refine h1.congr (fun n => ?_)
    simp only [Function.comp_apply, Equiv.neg_apply, hcoef, Complex.norm_conj,
      OMA.S_mo_141091.weight, Int.cast_neg, abs_neg]
  · filter_upwards [hnorm] with x hx
    rw [norm_inv, hx, inv_one]
  · refine Summable.of_nonneg_of_le (fun n => div_nonneg (sq_nonneg _) (hw n).le)
      (fun n => ?_) hsum
    rw [div_le_iff₀ (hw n)]
    unfold OMA.S_mo_141091.angularDerivative
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast]
    unfold OMA.S_mo_141091.weight
    have ha := abs_nonneg (n : ℝ)
    have hb := norm_nonneg (fourierCoeff f n)
    nlinarith [mul_nonneg ha (sq_nonneg ‖fourierCoeff f n‖), sq_nonneg ‖fourierCoeff f n‖]
  · intro g hg
    obtain ⟨_, hgs⟩ := hg
    have hS : Summable (fun n : ℤ => OMA.S_mo_141091.weight n * ‖fourierCoeff g n‖ ^ 2
        + OMA.S_mo_141091.weight n * ‖fourierCoeff f n‖ ^ 2) := hgs.add hsum
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hS
    unfold OMA.S_mo_141091.angularDerivative
    rw [norm_mul, Complex.norm_conj, norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast]
    unfold OMA.S_mo_141091.weight
    have ha := abs_nonneg (n : ℝ)
    have hb := norm_nonneg (fourierCoeff f n)
    have hc := norm_nonneg (fourierCoeff g n)
    nlinarith [mul_nonneg ha (sq_nonneg (‖fourierCoeff g n‖ - ‖fourierCoeff f n‖)),
      mul_nonneg ha (sq_nonneg ‖fourierCoeff g n‖), mul_nonneg ha (sq_nonneg ‖fourierCoeff f n‖),
      sq_nonneg ‖fourierCoeff g n‖, sq_nonneg ‖fourierCoeff f n‖]
  · rw [← tsum_div_const]
    refine tsum_congr (fun n => ?_)
    unfold OMA.S_mo_141091.angularDerivative
    rw [show (starRingEnd ℂ) (fourierCoeff f n) * (Complex.I * (n : ℂ) * fourierCoeff f n)
        = Complex.I * ((n : ℂ) * ((starRingEnd ℂ) (fourierCoeff f n) * fourierCoeff f n)) by ring,
      mul_div_cancel_left₀ _ Complex.I_ne_zero, Complex.conj_mul']
