import OMAStatements.S_mo_161127
import Mathlib
-- Credit: @pankajarm

open Real

theorem x207_hasDeriv (x : ℝ) :
    HasDerivAt (fun y => 2 * π * sin y / √(1 + sin y ^ 2))
      ((2 * π * cos x * √(1 + sin x ^ 2) -
        2 * π * sin x * ((2 * sin x * cos x) / (2 * √(1 + sin x ^ 2)))) /
        √(1 + sin x ^ 2) ^ 2) x := by
  have hu : HasDerivAt (fun y => 1 + sin y ^ 2) (2 * sin x * cos x) x := by
    have := ((hasDerivAt_sin x).fun_pow 2).const_add 1
    exact this.congr_deriv (by norm_num)
  have hpos : (0 : ℝ) < 1 + sin x ^ 2 := by positivity
  have hs := hu.sqrt hpos.ne'
  have hn : HasDerivAt (fun y => 2 * π * sin y) (2 * π * cos x) x :=
    (hasDerivAt_sin x).const_mul (2 * π)
  exact hn.div hs (Real.sqrt_pos.mpr hpos).ne'

theorem x207_eq (x : ℝ) :
    -(-cos x) / ((2 + cos x) * (1 + (-sin x) ^ 2) ^ 2) *
        (2 * π * (2 + cos x) * √(1 + (-sin x) ^ 2)) =
      (2 * π * cos x * √(1 + sin x ^ 2) -
        2 * π * sin x * ((2 * sin x * cos x) / (2 * √(1 + sin x ^ 2)))) /
        √(1 + sin x ^ 2) ^ 2 := by
  have hpos : (0 : ℝ) < 1 + sin x ^ 2 := by positivity
  have hS : (0 : ℝ) < √(1 + sin x ^ 2) := Real.sqrt_pos.mpr hpos
  have hS2 : √(1 + sin x ^ 2) ^ 2 = 1 + sin x ^ 2 := Real.sq_sqrt hpos.le
  have hc : (0 : ℝ) < 2 + cos x := by linarith [neg_one_le_cos x]
  rw [neg_sq]
  field_simp
  rw [show √(1 + sin x ^ 2) ^ 4 = (√(1 + sin x ^ 2) ^ 2) ^ 2 by ring, hS2]
  ring

theorem x207_cont : Continuous (fun x : ℝ =>
      (2 * π * cos x * √(1 + sin x ^ 2) -
        2 * π * sin x * ((2 * sin x * cos x) / (2 * √(1 + sin x ^ 2)))) /
        √(1 + sin x ^ 2) ^ 2) := by
  have hne : ∀ x : ℝ, √(1 + sin x ^ 2) ≠ 0 := fun x =>
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq : Continuous (fun x : ℝ => √(1 + sin x ^ 2)) := by fun_prop
  apply Continuous.div
  · apply Continuous.sub
    · fun_prop
    · apply Continuous.mul (by fun_prop)
      exact Continuous.div (by fun_prop) (by fun_prop) (fun x => by simpa using hne x)
  · fun_prop
  · intro x; exact pow_ne_zero _ (hne x)

theorem OMA.solution : type_of% @OMA.S_mo_161127.main := by
  intro r r' r'' κ_g K
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp only [r]; linarith [neg_one_le_cos x]
  · simp [κ_g, r']
  · simp [κ_g, r']
  · intro x h1 h2
    have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h2⟩
    simp only [K, r, r', r'', neg_neg, neg_sq]
    have : (0 : ℝ) < 2 + cos x := by linarith [neg_one_le_cos x]
    positivity
  · intro x h1 h2
    have hc : cos x < 0 := cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith [pi_pos])
    simp only [K, r, r', r'', neg_neg, neg_sq]
    have : (0 : ℝ) < 2 + cos x := by linarith [neg_one_le_cos x]
    apply div_neg_of_neg_of_pos (by linarith)
    positivity
  · simp only [K, r, r', r'']
    rw [show (fun x => -(-cos x) / ((2 + cos x) * (1 + (-sin x) ^ 2) ^ 2) *
        (2 * π * (2 + cos x) * √(1 + (-sin x) ^ 2))) = fun x =>
      (2 * π * cos x * √(1 + sin x ^ 2) -
        2 * π * sin x * ((2 * sin x * cos x) / (2 * √(1 + sin x ^ 2)))) /
        √(1 + sin x ^ 2) ^ 2 from funext x207_eq]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => x207_hasDeriv x)
      (x207_cont.intervalIntegrable _ _)]
    simp
