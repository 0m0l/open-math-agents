import OMAStatements.S_mo_221867
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_221867.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro lam m h
    have hpow : (OMA.S_mo_221867.loxMat lam) ^ m = OMA.S_mo_221867.loxMat (lam ^ m) := by
      have : ∀ a : ℂ, OMA.S_mo_221867.loxMat a = Matrix.diagonal ![a, a⁻¹] := by
        intro a
        ext i j
        fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_221867.loxMat]
      rw [this, this, Matrix.diagonal_pow]
      congr 1
      ext i
      fin_cases i <;> simp [inv_pow]
    refine ⟨?_, ?_, ?_, hpow, ?_⟩
    · simp [OMA.S_mo_221867.loxMat, Matrix.det_fin_two, h]
    · simp [OMA.S_mo_221867.loxMat, Matrix.trace_fin_two]
    · simp [OMA.S_mo_221867.loxMat, Matrix.trace_fin_two]
      field_simp
      ring
    · intro h1
      have h0 : (0:ℝ) < ‖lam‖ := by linarith
      refine ⟨?_, ?_, ?_⟩
      · rw [integral_inv_of_pos one_pos (by positivity), div_one, Real.log_pow]
        norm_num
      · have := Real.log_pos h1
        linarith
      · rw [norm_pow, Real.log_pow]
        ring
  · intro ell hl lam
    have hinv : lam⁻¹ = ((Real.exp (-(ell/2)) : ℝ) : ℂ) := by
      simp only [lam, Real.exp_neg, Complex.ofReal_inv]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have : Matrix.trace (OMA.S_mo_221867.loxMat lam) = lam + lam⁻¹ := by
        simp [OMA.S_mo_221867.loxMat, Matrix.trace_fin_two]
      rw [this, hinv]
      simp only [lam]
      rw [← Complex.ofReal_add, Real.cosh_eq]
      congr 1
      ring
    · rw [hinv]
      simp only [lam]
      rw [← Complex.ofReal_sub, Real.sinh_eq]
      congr 1
      ring
    · have : 1 < Real.cosh (ell/2) := Real.one_lt_cosh.2 (by positivity)
      linarith
    · simp only [lam]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.log_exp]
      ring
    · have h1 : Real.exp (-ell) = Real.exp (-(ell/2)) * Real.exp (-(ell/2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-ell/2) = Real.exp (-(ell/2)) := by
        congr 1; ring
      have h3 : Real.exp (ell/2) = (Real.exp (-(ell/2)))⁻¹ := by
        rw [Real.exp_neg, inv_inv]
      have h4 : Real.exp (-(ell/2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      have h5 := Real.exp_pos (-(ell/2))
      rw [Real.sinh_eq, h1, h2, h3]
      generalize Real.exp (-(ell/2)) = x at *
      have : 1 - x * x ≠ 0 := by nlinarith
      have hx : x ≠ 0 := h5.ne'
      field_simp
  · intro r s2 s3
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [s2]
      push_cast
      linear_combination (-(r:ℂ)^2) * Complex.I_sq
    · simp only [s3]
      push_cast
      linear_combination (-(r:ℂ)^2) * Complex.I_sq
    · nlinarith
    · nlinarith
