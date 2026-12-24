import OMAStatements.S_mo_322067
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_322067.main := by
  have p1 : ∀ (w a : ℝ), 0 < w → ∀ (α β : ℂ),
      α + β = (a : ℂ) → α * β = (w : ℂ) →
      ‖α‖ = Real.sqrt w → ‖β‖ = Real.sqrt w →
      a ^ 2 ≤ 4 * w ∧ |a| ≤ 2 * Real.sqrt w := by
    intro w a hw α β h1 h2 ha hb
    have h : |a| ≤ 2 * Real.sqrt w := by
      have := norm_add_le α β
      rw [h1, ha, hb, Complex.norm_real, Real.norm_eq_abs] at this
      linarith
    refine ⟨?_, h⟩
    have hs := Real.sq_sqrt hw.le
    have := pow_le_pow_left₀ (abs_nonneg a) h 2
    rw [sq_abs] at this
    nlinarith
  refine ⟨p1, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · intro w a hw h
    set d := Real.sqrt (4 * w - a ^ 2) with hd
    have hd2 : d ^ 2 = 4 * w - a ^ 2 := Real.sq_sqrt (by linarith)
    have n : ∀ e : ℝ, e ^ 2 = d ^ 2 → ‖(⟨a / 2, e / 2⟩ : ℂ)‖ = Real.sqrt w := by
      intro e he
      rw [Complex.norm_def, Complex.normSq_mk]
      congr 1
      nlinarith
    refine ⟨⟨a / 2, d / 2⟩, ⟨a / 2, (-d) / 2⟩, ?_, ?_, n d rfl, n (-d) (by ring)⟩
    · apply Complex.ext <;> simp <;> ring
    · apply Complex.ext
      · simp
        nlinarith
      · simp
        ring
  · rintro w a hw h ⟨α, β, h1, h2, ha, hb⟩
    have := (p1 w a hw α β h1 h2 ha hb).1
    linarith
  · intro p a
    have hp : (0:ℝ) ≤ p := Nat.cast_nonneg p
    have e : (2 * (p : ℝ) ^ 5 * Real.sqrt p) ^ 2 = 4 * (p : ℝ) ^ 11 := by
      rw [mul_pow, Real.sq_sqrt hp]; ring
    rw [← e, sq_le_sq, abs_of_nonneg (show (0:ℝ) ≤ 2 * (p : ℝ) ^ 5 * Real.sqrt p by positivity)]
