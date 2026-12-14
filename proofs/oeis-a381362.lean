import OMAStatements.S_oeis_a381362
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
open PowerSeries

open OMA.S_oeis_a381362

theorem OMA.solution : type_of% @OMA.S_oeis_a381362.main := by
  intro A hA0 hEq
  have hc (m : ℕ) : coeff (m + 1) ((1 + X) * (A + 1)) =
      coeff (m + 1) (A + 1) + coeff m (A + 1) := by
    rw [add_mul, one_mul, map_add, ← pow_one (X : PowerSeries ℤ),
      coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel]
  have h0 : coeff 0 (A + 1) = 2 := by
    rw [coeff_zero_eq_constantCoeff, map_add, hA0, map_one] <;> norm_num
  have heven (r : ℕ) : (2 : ℤ) ∣ coeff r (A + 1) := by
    induction r with
    | zero => rw [h0]
    | succ m ih =>
      refine (dvd_add_left ih).1 ?_
      rw [← hc, hEq, if_neg (by omega), zero_add]
      exact dvd_mul_right 2 _
  have hmod4 (r : ℕ) : coeff r (A + 1) % 4 = 2 := by
    induction r with
    | zero => rw [h0] <;> norm_num
    | succ m ih =>
      have : (4 : ℤ) ∣ coeff (m + 1) ((1 + X) * (A + 1)) := by
        rw [hEq, if_neg (by omega), zero_add, show (4 : ℤ) = 2 * 2 by norm_num]
        refine mul_dvd_mul_left 2 (Finset.dvd_sum fun n _ => ?_)
        rw [mul_assoc, mul_comm (1 + X), mul_assoc, coeff_mul]
        exact Finset.dvd_sum fun p _ => dvd_mul_of_dvd_left (heven p.1) _
      rw [hc] at this
      omega
  intro r hr
  have h := hmod4 r
  rw [map_add, coeff_one, if_neg (by omega), add_zero] at h
  exact h
