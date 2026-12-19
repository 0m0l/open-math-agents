import OMAStatements.S_mo_194317
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_194317.main := by
  refine ⟨fun s => 2 * riemannZeta (2 * s), fun s => 2 * completedRiemannZeta (2 * s),
    fun s hs => ?_, fun s => rfl, fun s hs => ?_, fun s => ?_⟩
  · have h2 : 1 < (2 * s).re := by simp; linarith
    simp only
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow h2, ← tsum_mul_left]
    congr 1
    funext n
    have hx : ((n : ℂ) + 1) ^ (2 * s) = (((n : ℂ) + 1) ^ (2 : ℕ)) ^ s := by
      rw [Complex.cpow_mul]
      · norm_cast
      · have : ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [this, ← Complex.ofReal_log (by positivity)]
        simp [Real.pi_pos]
      · have : ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [this, ← Complex.ofReal_log (by positivity)]
        simp [Real.pi_pos.le]
    rw [hx]; ring
  · have hne : (2 * s) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hG : (2 * s).Gammaℝ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    simp only
    rw [riemannZeta_def_of_ne_zero hne]
    field_simp
  · simp only
    rw [show 2 * (1 / 2 - s) = 1 - 2 * s by ring, completedRiemannZeta_one_sub]
