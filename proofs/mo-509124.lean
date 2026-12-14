import OMAStatements.S_mo_509124
import Mathlib

open Real

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509124.main) := by
  intro h
  have hp : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), 1 / ((k : ℝ) + 1) ^ (3 / 2 : ℝ) ≤
      3 - 2 / √((n : ℝ) + 1) := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      set a := √((n : ℝ) + 1); set b := √((n : ℝ) + 2)
      have ha0 : 0 < a := sqrt_pos.2 (by positivity)
      have hb0 : 0 < b := sqrt_pos.2 (by positivity)
      have ha2 : a ^ 2 = n + 1 := sq_sqrt (by positivity)
      have hb2 : b ^ 2 = n + 2 := sq_sqrt (by positivity)
      have hba : (b - a) * (a + b) = 1 := by nlinarith
      have hkey : a ≤ 2 * b ^ 2 * (b - a) := by
        nlinarith [mul_pos ha0 hb0, sqrt_le_sqrt (show (n : ℝ) + 1 ≤ n + 2 by linarith),
          show (a - 2 * b ^ 2 * (b - a)) * (a + b) = a * (a + b) - 2 * b ^ 2 by nlinarith]
      have hstep : 1 / b ^ 3 ≤ 2 / a - 2 / b := by
        rw [div_sub_div _ _ ha0.ne' hb0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos ha0 hb0, pow_pos hb0 3]
      have hr : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
      have hpw : ((n : ℝ) + 2) ^ (3 / 2 : ℝ) = b ^ 3 := by
        change ((n : ℝ) + 2) ^ (3 / 2 : ℝ) = √((n : ℝ) + 2) ^ 3
        rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
      rw [hr, hpw]; linarith
  have hT : ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ (3 / 2 : ℝ) ≤ 3 :=
    tsum_le_of_sum_range_le (fun _ => by positivity) fun n => by
      rcases n with _ | n
      · simp
      · linarith [hp n, show (0 : ℝ) ≤ 2 / √((n : ℝ) + 1) by positivity]
  have hT0 : 0 ≤ ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ (3 / 2 : ℝ) :=
    tsum_nonneg fun _ => by positivity
  have hs : √(2 / π ^ 4) < 1 / 2 := by
    rw [sqrt_lt' (by norm_num), div_lt_iff₀ (by positivity)]
    have := pi_gt_three; nlinarith [sq_nonneg (π ^ 2 - 9)]
  have h1 := (abs_lt.1 h).1
  have h2 : (2.028 : ℝ) - 0.001 = 2027 / 1000 := by norm_num
  nlinarith [sqrt_nonneg (2 / π ^ 4)]
