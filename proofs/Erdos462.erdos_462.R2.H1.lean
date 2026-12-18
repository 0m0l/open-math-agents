import OMAReductions.R_Erdos462_erdos_462_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos462_erdos_462_R2.H1 := by
  rintro ⟨C, c, hC, hc, hev⟩
  refine ⟨4 * C, c, by positivity, hc, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with x hx hx1
  refine hx.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.le_floor ?_)) (fun n _ _ => by positivity))
  push_cast
  have hL : (Nat.log 2 x : ℝ) ≤ 2 * Real.log x := by
    have : (Nat.log 2 x : ℝ) * Real.log 2 ≤ Real.log x := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (mod_cast Nat.pow_log_le_self 2 (by omega))
    nlinarith [Real.log_two_gt_d9, (Nat.log 2 x).cast_nonneg (α := ℝ)]
  nlinarith [show (C : ℝ) * Nat.sqrt x * (Nat.log 2 x) ^ 2 ≤ C * √x * (2 * Real.log x) ^ 2 by
    gcongr; exact Real.nat_sqrt_le_real_sqrt]
