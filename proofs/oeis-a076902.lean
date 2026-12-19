import OMAStatements.S_oeis_a076902
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/- Benoit Cloitre's A076902, statement #9175 and first proof #10609.
For q = floor(n/2), the error changes sign with an additional rounding
error of at most 1/3. For q ≥ 1 the ratio (n+1)/(q+1) is at least 3/2. -/
open OMA.S_oeis_a076902 Real Filter Topology

private lemma bound (n : ℕ) (hn : 0 < n) : |(a n : ℝ) - n/3| < log (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 1
    · obtain rfl : n = 1 := by omega
      rw [show a 1 = 1 by rw [a]; decide]
      norm_num
      linarith [log_two_gt_d9]
    let q := n/2
    have prev := ih q (by dsimp [q]; omega) (by dsimp [q]; omega)
    have lo : (2 : ℝ)*q ≤ n := by exact_mod_cast (show 2*q ≤ n by dsimp [q]; omega)
    have hi : (n : ℝ) ≤ 2*q+1 := by exact_mod_cast (show n ≤ 2*q+1 by dsimp [q]; omega)
    have one : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by dsimp [q]; omega)
    have gap := log_le_log (by positivity : 0 < (3/2 : ℝ)*(q+1))
      (show (3/2 : ℝ)*(q+1) ≤ n+1 by linarith)
    rw [log_mul (by norm_num) (by positivity)] at gap
    have third := one_sub_inv_le_log_of_pos (by norm_num : 0 < (3/2 : ℝ))
    norm_num at third
    rw [a, if_neg h, Int.cast_sub, Int.cast_natCast, abs_lt]
    change -log (n+1) < (q : ℝ) - a q - n/3 ∧ (q : ℝ) - a q - n/3 < log (n+1)
    rw [abs_lt] at prev
    constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a076902.main := by
  refine ⟨bound, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have lim : Tendsto (fun n : ℕ => log ((n : ℝ)+1) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (by simpa using lim.const_mul 3)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Real.norm_eq_abs, show (a n : ℝ) / (n / 3) - 1 = 3 * ((a n : ℝ) - n/3) / n by field_simp,
    abs_div, abs_mul, abs_of_pos pos, abs_of_pos (by norm_num : (0:ℝ)<3), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (bound n hn).le pos.le) (by norm_num)
