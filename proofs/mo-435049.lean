import OMAStatements.S_mo_435049
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_435049.main := by
  intro n c v p hn hc hv hp h
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : 0 < (n : ℝ) - 1 := by linarith
  have h₂ : 0 < (n : ℝ) - 2 := by linarith
  let a := (n : ℝ) / (n - 1 : ℝ)
  let b := ((n : ℝ) - 2) / (n - 1 : ℝ)
  let d := ((n : ℝ) - 1) / (n - 2 : ℝ)
  have hab : b + a = 2 := by
    unfold b a
    field_simp
    <;> ring
  have hbd : b * d = 1 := by
    unfold b d
    field_simp
  have H := h (2 * ((n : ℝ) - 1) * v / p) (by positivity)
  rw [div_mul_cancel₀ _ hp.ne',
      show 2 * v + 2 * ((n : ℝ) - 1) * v = 2 * n * v by ring,
      Real.mul_rpow (by positivity) hv.le] at H
  have K : v ^ b ≤ c * (2 * (n : ℝ)) ^ a / (2 * ((n : ℝ) - 1)) * p := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hv a)
    rw [← Real.rpow_add hv, hab, Real.rpow_two]
    change 2 * ((n : ℝ) - 1) * v / p * v ≤ c * ((2 * (n : ℝ)) ^ a * v ^ a) at H
    field_simp at H ⊢
    linarith
  have R := Real.rpow_le_rpow (Real.rpow_nonneg hv.le b) K
    (show 0 ≤ d by unfold d; positivity)
  rw [← Real.rpow_mul hv.le, hbd, Real.rpow_one,
      Real.mul_rpow (by positivity) hp.le] at R
  exact R
