import OMAStatements.S_mo_322067
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_322067.main := by
  have p1 : ∀ (w a : ℝ), 0 < w → ∀ (α β : ℂ),
      α + β = (a : ℂ) → α * β = (w : ℂ) →
      ‖α‖ = √w → ‖β‖ = √w →
      a ^ 2 ≤ 4 * w ∧ |a| ≤ 2 * √w := by
    intro w a hw α β h1 h2 ha hb
    have h : |a| ≤ 2 * √w := by simpa [h1, ha, hb, two_mul] using norm_add_le α β
    exact ⟨by nlinarith [Real.sq_sqrt hw.le, abs_le.1 h], h⟩
  refine ⟨p1, fun w a hw h => ?_,
    fun w a hw h ⟨α, β, h1, h2, ha, hb⟩ => (p1 w a hw α β h1 h2 ha hb).1.not_gt h,
    fun p a => ?_, by norm_num, by norm_num, by norm_num⟩
  · have hd := Real.sq_sqrt (by linarith : 0 ≤ 4 * w - a ^ 2)
    have n : ∀ e : ℝ, e ^ 2 = 4 * w - a ^ 2 → ‖(⟨a / 2, e / 2⟩ : ℂ)‖ = √w := fun e he => by
      rw [Complex.norm_def, Complex.normSq_mk]
      congr 1
      nlinarith
    exact ⟨⟨a / 2, √(4 * w - a ^ 2) / 2⟩, ⟨a / 2, -√(4 * w - a ^ 2) / 2⟩,
      by apply Complex.ext <;> simp <;> ring, by apply Complex.ext <;> simp <;> nlinarith,
      n _ hd, n _ (by rw [neg_sq, hd])⟩
  · rw [show 4 * (p : ℝ) ^ 11 = (2 * p ^ 5 * √p) ^ 2 by
      rw [mul_pow, Real.sq_sqrt p.cast_nonneg]; ring, sq_le_sq,
      abs_of_nonneg (a := 2 * (p : ℝ) ^ 5 * √p) (by positivity)]
