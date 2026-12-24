import OMAStatements.S_mo_221867
import Mathlib

open MeasureTheory OMA.S_mo_221867

theorem OMA.solution : type_of% @OMA.S_mo_221867.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Diagonal SL_2(C) loxodromic matrix, H^3 translation length, power additivity
    intro lam m hlam
    have hdet : Matrix.det (loxMat lam) = 1 := by
      unfold loxMat; rw [Matrix.det_fin_two]; simp [mul_inv_cancel₀ hlam]
    have htr : Matrix.trace (loxMat lam) = lam + lam⁻¹ := by
      unfold loxMat Matrix.trace; simp [Fin.sum_univ_two]
    have hdisc : (Matrix.trace (loxMat lam)) ^ 2 - 4 = (lam - lam⁻¹) ^ 2 := by
      rw [htr]; field_simp [hlam]; ring
    have hpow : (loxMat lam) ^ m = loxMat (lam ^ m) := by
      induction m with
      | zero =>
        ext i j; fin_cases i <;> fin_cases j <;> simp [loxMat]
      | succ m ih =>
        rw [pow_succ, ih]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [loxMat, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
        exact mul_comm _ _
    refine ⟨hdet, htr, hdisc, hpow, ?_⟩
    intro hgt
    have hn_pos : 0 < ‖lam‖ := by linarith
    have hint : ∫ y in (1 : ℝ)..(‖lam‖ ^ 2), y⁻¹ = 2 * Real.log ‖lam‖ := by
      rw [integral_inv_of_pos (by norm_num : (0 : ℝ) < 1) (sq_pos_of_pos hn_pos),
        div_one, Real.log_pow]
      ring
    have hlog_pos : 0 < 2 * Real.log ‖lam‖ := by linarith [Real.log_pos hgt]
    have hadd : 2 * Real.log ‖lam ^ m‖ = (m : ℝ) * (2 * Real.log ‖lam‖) := by
      rw [norm_pow, Real.log_pow]; ring
    exact ⟨hint, hlog_pos, hadd⟩
  · -- (2) Fuchsian real specialization and Selberg orbital factor
    intro ell hell
    dsimp only
    set lam : ℂ := ((Real.exp (ell / 2) : ℝ) : ℂ)
    have hinv_exp : (Real.exp (ell / 2))⁻¹ = Real.exp (-(ell / 2)) := (Real.exp_neg _).symm
    have hlam_inv : lam⁻¹ = ((Real.exp (-(ell / 2)) : ℝ) : ℂ) := by
      dsimp only [lam]; rw [← Complex.ofReal_inv, hinv_exp]
    have htr : Matrix.trace (loxMat lam) = ((2 * Real.cosh (ell / 2) : ℝ) : ℂ) := by
      unfold loxMat Matrix.trace
      simp only [Matrix.diag_apply, Matrix.of_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hlam_inv]; dsimp only [lam]
      rw [← Complex.ofReal_add, Real.cosh_eq]; congr 1; ring
    have hdiff : lam - lam⁻¹ = ((2 * Real.sinh (ell / 2) : ℝ) : ℂ) := by
      rw [hlam_inv]; dsimp only [lam]
      rw [← Complex.ofReal_sub, Real.sinh_eq]; congr 1; ring
    have hcosh_gt : 2 < 2 * Real.cosh (ell / 2) := by
      rw [Real.cosh_eq]
      have h1 : 0 < Real.exp (ell / 2) := Real.exp_pos _
      have h2 : Real.exp (ell / 2) * Real.exp (-(ell / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hne : Real.exp (ell / 2) ≠ 1 := by
        intro h; have := Real.exp_injective (h.trans Real.exp_zero.symm); linarith
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
    have hlen : 2 * Real.log ‖lam‖ = ell := by
      dsimp only [lam]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp]; ring
    have horb : (2 * Real.sinh (ell / 2))⁻¹ = Real.exp (-ell / 2) / (1 - Real.exp (-ell)) := by
      rw [Real.sinh_eq]
      have he1 : Real.exp (ell / 2) * Real.exp (-ell / 2) = 1 := by
        rw [← Real.exp_add, show ell / 2 + -ell / 2 = 0 by ring, Real.exp_zero]
      have he2 : Real.exp (ell / 2) * Real.exp (-ell) = Real.exp (-ell / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have he_neg : Real.exp (-(ell / 2)) = Real.exp (-ell / 2) := by congr 1; ring
      have hpos : Real.exp (ell / 2) ≠ 0 := (Real.exp_pos _).ne'
      have hden1 : 1 - Real.exp (-ell) ≠ 0 := by
        have : Real.exp (-ell) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        linarith
      have hden2 : Real.exp (ell / 2) - Real.exp (-(ell / 2)) ≠ 0 := by
        have h1 : 1 < Real.exp (ell / 2) := Real.one_lt_exp_iff.mpr (by linarith)
        have h2 : Real.exp (-(ell / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        linarith
      rw [show 2 * ((Real.exp (ell / 2) - Real.exp (-(ell / 2))) / 2) =
          Real.exp (ell / 2) - Real.exp (-(ell / 2)) by ring]
      field_simp [hden1, hden2]
      have h3 : Real.exp (-ell / 2) * Real.exp (-ell / 2) = Real.exp (-ell) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [mul_sub, he_neg, mul_comm (Real.exp (-ell / 2)) (Real.exp (ell / 2)), he1, h3]
    exact ⟨htr, hdiff, hcosh_gt, hlen, horb⟩
  · -- (3) Selberg spectral parameter duality for H^2 and H^3
    intro r
    dsimp only
    refine ⟨?_, ?_, by nlinarith [sq_nonneg r], by nlinarith [sq_nonneg r]⟩
    · push_cast; ring_nf; rw [Complex.I_sq]; ring
    · push_cast; ring_nf; rw [Complex.I_sq]; ring
