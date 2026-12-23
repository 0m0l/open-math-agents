import OMAStatements.S_mo_476798
import Mathlib

open OMA.S_mo_476798

lemma h476_weak (n : ℕ) : weakSq (lp.single 2 n (1 : ℂ) : H) = 1 / ((n : ℝ) + 1) ^ 2 := by
  unfold weakSq
  rw [tsum_eq_single n]
  · rw [lp.single_apply_self]
    simp
  · intro m hm
    rw [lp.single_apply_ne _ _ _ hm]
    simp

lemma h476_norm (n : ℕ) : ‖(lp.single 2 n (1 : ℂ) : H)‖ = 1 := by
  rw [lp.norm_single (by norm_num)]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_476798.main := by
  refine ⟨fun D C lam h u => ?_, ⟨-(innerSL ℂ), ?_, ?_, ?_⟩⟩
  · rw [Complex.add_re, Complex.ofReal_re]
    linarith [h u]
  · intro u
    simp only [ContinuousLinearMap.neg_apply, innerSL_apply_apply, norm_neg]
    rw [inner_self_eq_norm_sq_to_K]
    simp
  · rintro ⟨C, hC, lam, h⟩
    obtain ⟨n, hn⟩ := exists_nat_gt |lam|
    have := h (lp.single 2 n (1 : ℂ))
    rw [h476_weak, h476_norm] at this
    simp only [ContinuousLinearMap.neg_apply, innerSL_apply_apply] at this
    rw [inner_self_eq_norm_sq_to_K, h476_norm] at this
    simp at this
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    have hle : lam / ((n : ℝ) + 1) ^ 2 < 1 := by
      rw [div_lt_one hpos]
      have : |lam| < (n : ℝ) + 1 := by linarith
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      nlinarith [le_abs_self lam, abs_nonneg lam]
    have : lam * (((n : ℝ) + 1) ^ 2)⁻¹ = lam / ((n : ℝ) + 1) ^ 2 := by ring
    linarith
  · intro R
    obtain ⟨n, hn⟩ := exists_nat_gt R
    refine ⟨((n : ℝ) + 1) ^ 2, ?_, by positivity, lp.single 2 n (1 : ℂ), h476_norm n, ?_⟩
    · nlinarith
    · rw [h476_weak]
      simp only [ContinuousLinearMap.neg_apply, innerSL_apply_apply]
      rw [inner_self_eq_norm_sq_to_K, h476_norm]
      have hpos : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      rw [mul_one_div_cancel hpos]
      simp
