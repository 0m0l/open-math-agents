import OMAStatements.S_arxiv_2401_10507
import Mathlib

open OMA.S_arxiv_2401_10507

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_10507.main := by
  intro n
  refine ⟨fun x => ?_, fun y hy hne => ?_, fun x t ht _ => ?_⟩
  · have hd : (0 : ℝ) < 4 + ‖x‖ ^ 2 := by positivity
    have hP : ∀ s : ℝ, s = 4 / (4 + ‖x‖ ^ 2) →
        ((s * 1 + (1 - s) * (-1), s • x + (1 - s) • 0) : ℝ × EuclideanSpace ℝ (Fin n)) = P n x :=
      fun s h => h ▸ Prod.ext (by simp only [P]; field_simp; ring) (by simp [P])
    refine ⟨?_, ⟨_, by positivity, ?_, (hP _ rfl).symm⟩, fun h => ?_, fun s hs hne => ?_, ?_⟩
    · simp only [P, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp
      ring
    · rw [div_le_one hd]; nlinarith [sq_nonneg ‖x‖]
    · have h1 := congrArg Prod.fst h
      simp only [P] at h1
      rw [div_eq_iff hd.ne'] at h1
      linarith
    · simp only [smul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hs
      rcases mul_eq_zero.1 (show s * (s * (4 + ‖x‖ ^ 2) - 4) = 0 by linarith) with rfl | h
      · exact (hne (by simp)).elim
      · exact hP s (eq_div_of_mul_eq hd.ne' (by linarith))
    · simp only [sigma, P, smul_smul]
      have : 2 / (1 + (4 - ‖x‖ ^ 2) / (4 + ‖x‖ ^ 2)) * (4 / (4 + ‖x‖ ^ 2)) = 1 := by
        field_simp; ring
      rw [this, one_smul]
  · have h1y : 1 + y.1 ≠ 0 := fun h0 =>
      hne (Prod.ext (by linarith) (norm_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith))))
    refine ⟨⟨2 / (1 + y.1), Prod.ext (by field_simp; ring) (by simp [sigma])⟩, ?_⟩
    have hn : ‖sigma n y‖ ^ 2 = 4 * (1 - y.1) / (1 + y.1) := by
      simp only [sigma, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [show ‖y.2‖ ^ 2 = 1 - y.1 ^ 2 by linarith]
      field_simp
      ring
    have h4p : 4 + ‖sigma n y‖ ^ 2 = 8 / (1 + y.1) := by rw [hn]; field_simp; ring
    have h4m : 4 - ‖sigma n y‖ ^ 2 = 8 * y.1 / (1 + y.1) := by rw [hn]; field_simp; ring
    refine Prod.ext (by simp only [P, h4p, h4m]; field_simp) ?_
    simp only [P, h4p]
    simp only [sigma, smul_smul]
    have : 4 / (8 / (1 + y.1)) * (2 / (1 + y.1)) = 1 := by field_simp; ring
    rw [this, one_smul]
  · simp only [P]
    rw [div_le_iff₀ (by positivity), div_le_iff₀ (by linarith)]
    constructor <;> intro h <;> linarith
