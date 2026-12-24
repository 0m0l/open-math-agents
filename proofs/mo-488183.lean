import OMAStatements.S_mo_488183
import Mathlib
namespace OMA_H_O
open MeasureTheory
theorem coeff (f : C(AddCircle (1 : ℝ), ℂ)) (a : AddCircle (1 : ℝ)) (n : ℤ) :
    fourierCoeff (fun z ↦ f (z + a)) n = fourier n a * fourierCoeff f n := by
  unfold fourierCoeff
  rw [← integral_add_right_eq_self (fun t ↦ fourier (-n) t • f t) a, ← integral_const_mul]
  congr 1
  funext t
  have h : (fourier (-n) t : ℂ) = fourier n a * fourier (-n) (t + a) := by
    rw [fourier_apply, fourier_apply, fourier_apply, ← Circle.coe_mul, ← AddCircle.toCircle_add]
    congr 2
    rw [smul_add, neg_smul, neg_smul]
    abel
  simp only [smul_eq_mul]
  rw [h, mul_assoc]
end OMA_H_O
theorem OMA.solution : type_of% @OMA.S_mo_488183.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro G X V ι _ _ _ _ π emb hequiv v x₀ y hwy
    have h0 : emb (π y v) x₀ ≠ 0 := by rw [hequiv]; exact hwy
    refine ⟨h0, ?_, ?_⟩
    · intro g hg
      by_contra! h
      simp only [h] at hg
      exact h0 (hg.unique hasSum_zero)
    · intro S g hg
      by_contra! h
      exact h0 (hg ▸ Finset.sum_eq_zero h)
  · intro z w
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Matrix.SpecialLinearGroup (Fin 2) ℝ) z w
    exact ⟨g⁻¹, by rw [inv_inv]; exact hg⟩
  · rintro f ⟨w, hw⟩ z
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Matrix.SpecialLinearGroup (Fin 2) ℝ) z w
    exact ⟨g⁻¹, by rw [inv_inv, hg]; exact hw⟩
  · intro f hf
    refine ⟨has_pointwise_sum_fourier_series_of_summable hf, ?_⟩
    intro w x hw gw
    have hc : ∀ n : ℤ, fourierCoeff gw n = fourier n (w - x) * fourierCoeff f n :=
      fun n ↦ OMA_H_O.coeff f (w - x) n
    have hs : Summable (fourierCoeff gw) := by
      refine Summable.of_norm_bounded hf.norm fun n ↦ ?_
      rw [hc, norm_mul, fourier_apply, Circle.norm_coe, one_mul]
    refine ⟨hc, hs, ?_⟩
    by_contra! h
    have h1 := has_pointwise_sum_fourier_series_of_summable hs x
    simp only [h] at h1
    have h2 : gw x = 0 := h1.unique hasSum_zero
    apply hw
    have h3 : gw x = f (x + (w - x)) := rfl
    rw [← h2, h3, add_sub_cancel]
  · exact fun z ↦ ModularForm.discriminant_ne_zero z
  · exact fun z ↦ ModularForm.eta_ne_zero z.2
  · exact fun z ↦ ModularForm.discriminant_eq_q_prod z
