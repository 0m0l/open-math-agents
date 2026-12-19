import OMAStatements.S_mo_260279
import Mathlib
open PowerSeries OMA.S_mo_260279

private lemma cancelFactors (a b c d : ℚ) (hc : c ≠ 0) (hd : d ≠ 0) : a * (-1) / (b * (d*c)) * c * d = -(a/b) := by
  by_cases hb : b = 0
  · simp [hb]
  · field_simp [hb,hc,hd] <;> ring

private lemma recCoef (m : ℕ) : coef (m+4) * ((m:ℚ)+4) * ((m:ℚ)+3) = -coef m := by
  by_cases h : 4 ∣ m
  · obtain ⟨k,rfl⟩ := h
    have he : 4*k+4 = 4*(k+1) := by omega
    simp only [he, coef, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k+1), pow_succ]
    push_cast
    rw [show 4*((k:ℚ)+1)-1 = 4*k+3 by ring, show 4*((k:ℚ)+1) = 4*k+4 by ring]
    apply cancelFactors <;> positivity
  · have hh : ¬4 ∣ m+4 := by omega
    simp [coef,h,hh]

private lemma de : d⁄dX ℚ (d⁄dX ℚ z) = -(X ^ 2 * z) := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_derivative, map_neg, coeff_X_pow_mul']
  cases n with
  | zero => norm_num [z,coef]
  | succ n => cases n with
    | zero => norm_num [z,coef]
    | succ m =>
      norm_num [z,Nat.succ_eq_add_one,add_assoc]
      exact recCoef m

theorem OMA.solution : type_of% @OMA.S_mo_260279.main := by
  refine ⟨de, ?_, ?_⟩
  · have hz : constantCoeff z ≠ 0 := by rw [← coeff_zero_eq_constantCoeff]; norm_num [z,coef]
    have hi := PowerSeries.inv_mul_cancel z hz
    simp [de]
    linear_combination (X : PowerSeries ℚ)^2 * hi
  · norm_num [z,coef, Finset.prod_Icc_succ_top]
