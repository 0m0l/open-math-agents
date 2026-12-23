import OMAStatements.S_mo_357664
import Mathlib
open Real

open OMA.S_mo_357664

private theorem equal_cost (t : ℝ) (ht : 0 < t) :
    cost 4 1 (1 / 2) (1 / 2) t = t * log (t / 2) + 5 / 2 - t := by
  have hlogs : log (t / 4) + log (t / 1) = 2 * log (t / 2) := calc
    _ = log ((t / 4) * (t / 1)) :=
      (log_mul (div_ne_zero ht.ne' (by norm_num)) (div_ne_zero ht.ne' one_ne_zero)).symm
    _ = log ((t / 2) ^ 2) := by ring_nf
    _ = _ := by norm_num [log_pow]
  unfold cost kl
  linear_combination (t / 2) * hlogs

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357664.main) := by
  intro h
  have hle := (h 4 1 (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have hG : geometric 4 1 (1 / 2) (1 / 2) = 2 := by
    have hroot : √(4 : ℝ) = 2 := (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    unfold geometric
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, div_one, one_rpow, mul_one,
      rpow_div_two_eq_sqrt 1 (by norm_num), rpow_one, hroot]
  have hH : S_mo_357664.harmonic 4 1 (1 / 2) (1 / 2) = 8 / 5 := by unfold S_mo_357664.harmonic; norm_num
  rw [hG, hH, equal_cost _ (by norm_num), equal_cost _ (by norm_num)] at hle
  have hlog := self_sub_one_lt_mul_log (x := (4 / 5 : ℝ)) (by norm_num) (by norm_num)
  norm_num at hle hlog
  linarith
