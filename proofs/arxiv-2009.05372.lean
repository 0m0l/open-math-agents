import OMAStatements.S_arxiv_2009_05372
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_05372.main := by
  intro p C D hp hC hD hrec j
  have hp0 : 0 < p := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith [hp]
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : Real.log C + p * Real.log (D j) - 2 * ((j : ℝ) + 1) * Real.log p
        ≤ Real.log (D (j + 1)) := by
      have hpos : 0 < C * D j ^ p / p ^ (2 * (j + 1)) := by
        have := Real.rpow_pos_of_pos (hD j) p
        positivity
      have h1 := Real.log_le_log hpos (hrec j)
      rw [Real.log_div (mul_pos hC (Real.rpow_pos_of_pos (hD j) p)).ne' (pow_pos hp0 _).ne',
        Real.log_mul (ne_of_gt hC) (ne_of_gt (Real.rpow_pos_of_pos (hD j) p)),
        Real.log_rpow (hD j), Real.log_pow] at h1
      push_cast at h1
      linarith
    have hmul := mul_le_mul_of_nonneg_left ih hp0.le
    have key : p ^ (j + 1) * Real.log (D 0)
        - 2 * Real.log p / (p - 1) * ((p ^ (j + 1 + 1) - p) / (p - 1) - ((j + 1 : ℕ) : ℝ))
        + (p ^ (j + 1) - 1) * Real.log C / (p - 1)
        = Real.log C + p * (p ^ j * Real.log (D 0)
        - 2 * Real.log p / (p - 1) * ((p ^ (j + 1) - p) / (p - 1) - j)
        + (p ^ j - 1) * Real.log C / (p - 1)) - 2 * ((j : ℝ) + 1) * Real.log p := by
      push_cast
      field_simp
      ring
    rw [key]
    linarith
