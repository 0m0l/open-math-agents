import OMAStatements.S_mo_350101

/-!
Source: https://mathoverflow.net/questions/350101
Credit: @Kay0k1

Explicit mesh-to-continuum error bound for the Atkinson approximation. For a monotone second moment I and total approximant F (main terms plus sums), endpoint certificates C log² and local oscillation D log² give constant 4C+D on cells with right endpoint at most the square of the left. No numerical endpoint or oscillation estimates supplied.
-/

open OMA.S_mo_350101

theorem OMA.solution : type_of% @OMA.S_mo_350101.main := by
  intro I F a t b C D hi ha hat htb hb hc x y u v
  have la := Real.log_nonneg ha
  have lt := Real.log_le_log (by linarith : 0 < a) hat
  have lb := Real.log_le_log (by linarith : 0 < b) hb
  rw [Real.log_pow] at lb
  norm_num at lb
  have lbt := Real.log_nonneg (show 1 ≤ b by linarith)
  have ca := mul_le_mul_of_nonneg_left (show (Real.log a)^2 ≤ 4*(Real.log t)^2 by nlinarith) hc
  have cb := mul_le_mul_of_nonneg_left (show (Real.log b)^2 ≤ 4*(Real.log t)^2 by nlinarith) hc
  rw [abs_le] at x y u v ⊢
  constructor
  · linarith [hi hat]
  · linarith [hi htb]
