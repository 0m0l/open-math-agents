import OMAReductions.R_oeis_a287233_R1
import Mathlib

open OMA.S_oeis_a287233

theorem OMA.solution : OMA.R_oeis_a287233_R1.H1 := by
  rintro ⟨k, hk, C, h⟩
  refine ⟨(k : ℝ), by exact_mod_cast hk, ?_⟩
  have log3le : ∀ m : ℕ, 0 < m → (Nat.log 3 m : ℝ) ≤ Real.log m := by
    intro m hm
    have h3 : 3 ^ Nat.log 3 m ≤ m := Nat.pow_log_le_self 3 hm.ne'
    have h3R : (3 : ℝ) ^ Nat.log 3 m ≤ m := by exact_mod_cast h3
    have := Real.log_le_log (by positivity) h3R
    rw [Real.log_pow] at this
    have hl3 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    have hL0 : (0 : ℝ) ≤ Nat.log 3 m := Nat.cast_nonneg _
    nlinarith
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ), ?_⟩
  filter_upwards [h, Filter.eventually_ge_atTop 1] with m hm hm1
  have h2m : (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) := by push_cast; ring
  rw [h2m, Real.rpow_natCast]
  have hlog0 : 0 ≤ Real.log ((2 * m : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * m by omega))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (pow_nonneg hlog0 _)]
  have hR : (Set.ncard {x : ℕ | s x = 2 * m} : ℝ) ≤ (C : ℝ) * (Nat.log 3 (2 * m) : ℝ) ^ k := by
    exact_mod_cast hm
  have hle := pow_le_pow_left₀ (Nat.cast_nonneg _) (log3le (2 * m) (by omega)) k
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  nlinarith
