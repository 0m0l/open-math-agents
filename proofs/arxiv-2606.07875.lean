import OMAStatements.S_arxiv_2606_07875
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_07875.main := by
  intro H _ _ _ S T r e hr hT he
  have bound (v : EuclideanSpace ℝ (Fin 2)) : (Real.sqrt r - e) * ‖v‖ ≤ ‖S v‖ := by
    have hs : (Real.sqrt r * ‖v‖)^2 ≤ ‖T v‖^2 := by
      rw [mul_pow, Real.sq_sqrt hr.le]
      exact hT v
    have ht : Real.sqrt r * ‖v‖ ≤ ‖T v‖ := by
      by_contra! hn
      exact (not_lt_of_ge hs) (by gcongr)
    have hd := ((S-T).le_opNorm v).trans (mul_le_mul_of_nonneg_right he (norm_nonneg v))
    change ‖S v - T v‖ ≤ _ at hd
    have hu := norm_sub_norm_le (T v) (S v)
    rw [norm_sub_rev] at hu
    linarith
  constructor
  · intro v
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rcases le_total (Real.sqrt r - e) 0 with h|h
    · simp [max_eq_right h]
    · simpa [max_eq_left h] using bound v
  · intro h x y hxy
    have hb := bound (x-y)
    simp [map_sub, hxy] at hb
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hb (sub_pos.mpr h)) (norm_nonneg _)))
