import OMAStatements.S_mo_232736
import Mathlib

namespace OMA_H_S
open OMA.S_mo_232736

lemma det_lef (ω : Fin 6 → ℝ) : (lefMat ω).det = (pfaff4 ω) ^ 2 := by
  unfold lefMat pfaff4
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_232736.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ω
    refine ⟨OMA_H_S.det_lef ω, ?_⟩
    rw [OMA_H_S.det_lef, isUnit_iff_ne_zero]
    exact pow_ne_zero_iff two_ne_zero
  · intro n H₀ H₁ t h0 h1 p0 p1 ht0 ht1 Ht
    refine ⟨?_, ?_⟩
    · simp only [Ht, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, h0, h1, Complex.star_def, Complex.conj_ofReal]
    · intro v hv
      have a := p0 v hv
      have b := p1 v hv
      simp only [Ht, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
      rcases eq_or_lt_of_le ht0 with h | h
      · subst h; simpa using a
      · have c := mul_pos h b
        have d := mul_nonneg (sub_nonneg.2 ht1) a.le
        linarith
  · intro ω₀ ω₁ ωm
    have h : OMA.S_mo_232736.pfaff4 ωm = 0 := by
      simp [OMA.S_mo_232736.pfaff4, ωm, ω₀, ω₁]
    refine ⟨?_, ?_, h, ?_⟩
    · simp [OMA.S_mo_232736.pfaff4, ω₀]
    · simp [OMA.S_mo_232736.pfaff4, ω₁]
    · rw [OMA_H_S.det_lef, h]; norm_num
  · intro t ω₀ ω₁ ωt
    have h : OMA.S_mo_232736.pfaff4 ωt = 1 := by
      simp [OMA.S_mo_232736.pfaff4, ωt, ω₀, ω₁]
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t / 2)]
    exact ⟨h, by rw [OMA_H_S.det_lef, h]; norm_num⟩
