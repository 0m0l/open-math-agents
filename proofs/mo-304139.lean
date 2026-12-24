import OMAStatements.S_mo_304139
import Mathlib

open OMA.S_mo_304139

theorem OMA.solution : type_of% @OMA.S_mo_304139.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) U(1) ⊂ SU(2) embedding trace and Chern-Weil density
    intro f
    have htr : (u1InSu2 f).trace = 0 := by
      simp [u1InSu2, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hsk : (u1InSu2 f).conjTranspose = -u1InSu2 f := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [u1InSu2, Matrix.conjTranspose_apply, Complex.conj_ofReal]
    have hsq : (u1InSu2 f * u1InSu2 f).trace = ((-2 * f ^ 2 : ℝ) : ℂ) := by
      simp [u1InSu2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
      push_cast; ring_nf; simp [Complex.I_sq]
    have hcw : (u1InSu2 f * u1InSu2 f).trace.re / (8 * Real.pi ^ 2) = -(f ^ 2 / (4 * Real.pi ^ 2)) := by
      rw [hsq, Complex.ofReal_re]
      field_simp [Real.pi_pos.ne']; ring
    exact ⟨htr, hsk, hsq, hcw⟩
  · -- (2) SO(3) -> SU(2) Dynkin index 4 vs complexification SO(3) -> SU(3) index 1
    intro θ
    have hsk : (so3Adjoint θ).transpose = -so3Adjoint θ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [so3Adjoint]
    have htr3 : (so3Adjoint θ * so3Adjoint θ).trace = -2 * θ ^ 2 := by
      simp [so3Adjoint, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]; ring
    have htr2 : (su2Cartan θ * su2Cartan θ).trace.re = -(θ ^ 2 / 2) := by
      have h : (su2Cartan θ * su2Cartan θ).trace = ((-(θ ^ 2 / 2) : ℝ) : ℂ) := by
        simp [su2Cartan, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
        push_cast; ring_nf; simp [Complex.I_sq]; ring
      rw [h, Complex.ofReal_re]
    have h4 : (so3Adjoint θ * so3Adjoint θ).trace = 4 * (su2Cartan θ * su2Cartan θ).trace.re := by
      rw [htr3, htr2]; ring
    have h1 : ((so3Adjoint θ).map (fun x : ℝ => (x : ℂ)) * (so3Adjoint θ).map (fun x : ℝ => (x : ℂ))).trace.re =
        (so3Adjoint θ * so3Adjoint θ).trace := by
      rw [htr3]
      have h : ((so3Adjoint θ).map (fun x : ℝ => (x : ℂ)) * (so3Adjoint θ).map (fun x : ℝ => (x : ℂ))).trace =
          ((-2 * θ ^ 2 : ℝ) : ℂ) := by
        simp [so3Adjoint, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
        push_cast; ring
      rw [h, Complex.ofReal_re]
    exact ⟨hsk, htr3, htr2, h4, h1⟩
  · -- (3) Squares modulo 4 (non-spin quantization 1/4)
    intro x
    have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    have hq : x = 4 * (x / 4) + x % 4 := by omega
    rcases h with h0 | h1 | h2 | h3
    · left; rw [hq, h0]; ring_nf; omega
    · right; rw [hq, h1]; ring_nf; omega
    · left; rw [hq, h2]; ring_nf; omega
    · right; rw [hq, h3]; ring_nf; omega
  · -- (4) Even bilinear form -> half-integer spin quantization 1/2
    intro a b c x₀ x₁ ⟨ka, hka⟩ ⟨kc, hkc⟩
    refine ⟨ka * x₀ ^ 2 + b * x₀ * x₁ + kc * x₁ ^ 2, ?_⟩
    subst hka; subst hkc
    push_cast; ring
  · -- (5) Negative-definiteness of Re tr(M^2) on skew-Hermitian 2x2 matrices
    intro M hM
    have h00 : star (M 0 0) = -M 0 0 := by
      have := congrFun (congrFun hM 0) 0; simpa [Matrix.conjTranspose_apply] using this
    have h11 : star (M 1 1) = -M 1 1 := by
      have := congrFun (congrFun hM 1) 1; simpa [Matrix.conjTranspose_apply] using this
    have h01 : star (M 1 0) = -M 0 1 := by
      have := congrFun (congrFun hM 0) 1; simpa [Matrix.conjTranspose_apply] using this
    have h10 : M 1 0 = -star (M 0 1) := by
      have := congrArg star h01; simpa using this
    have hr00 : (M 0 0).re = 0 := by
      have := congrArg Complex.re h00
      simp [Complex.conj_re] at this; linarith
    have hr11 : (M 1 1).re = 0 := by
      have := congrArg Complex.re h11
      simp [Complex.conj_re] at this; linarith
    have htr : (M * M).trace.re =
        -((M 0 0).im ^ 2 + (M 1 1).im ^ 2 + 2 * ((M 0 1).re ^ 2 + (M 0 1).im ^ 2)) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, h10,
        Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, hr00, hr11]
      ring
    rw [htr]
    refine ⟨by nlinarith [sq_nonneg (M 0 0).im, sq_nonneg (M 1 1).im, sq_nonneg (M 0 1).re, sq_nonneg (M 0 1).im], ?_⟩
    constructor
    · intro h0
      have hi00 : (M 0 0).im = 0 := by nlinarith [sq_nonneg (M 0 0).im, sq_nonneg (M 1 1).im, sq_nonneg (M 0 1).re, sq_nonneg (M 0 1).im]
      have hi11 : (M 1 1).im = 0 := by nlinarith [sq_nonneg (M 0 0).im, sq_nonneg (M 1 1).im, sq_nonneg (M 0 1).re, sq_nonneg (M 0 1).im]
      have hr01 : (M 0 1).re = 0 := by nlinarith [sq_nonneg (M 0 0).im, sq_nonneg (M 1 1).im, sq_nonneg (M 0 1).re, sq_nonneg (M 0 1).im]
      have hi01 : (M 0 1).im = 0 := by nlinarith [sq_nonneg (M 0 0).im, sq_nonneg (M 1 1).im, sq_nonneg (M 0 1).re, sq_nonneg (M 0 1).im]
      have hm00 : M 0 0 = 0 := Complex.ext hr00 hi00
      have hm11 : M 1 1 = 0 := Complex.ext hr11 hi11
      have hm01 : M 0 1 = 0 := Complex.ext hr01 hi01
      have hm10 : M 1 0 = 0 := by rw [h10, hm01]; simp
      ext i j; fin_cases i <;> fin_cases j <;> simp [hm00, hm01, hm10, hm11]
    · rintro rfl; simp
