import OMAReductions.R_oeis_a391118_R1
open Nat

open OMA.S_oeis_a391118

theorem OMA.solution : OMA.R_oeis_a391118_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨(C : ℝ), fun n hn b hb hex => ?_⟩
  obtain ⟨b', hb', hlt, hle⟩ := hC n hn b hb hex
  refine ⟨b', hb', hlt, ?_⟩
  have hk : (log 3 n : ℝ) ≤ Real.log n := by
    nlinarith [Real.log_le_log (by positivity : (0 : ℝ) < 3 ^ log 3 n)
      (show (3 : ℝ) ^ log 3 n ≤ (n : ℝ) from by
        exact_mod_cast pow_log_le_self 3 (by omega : n ≠ 0)),
      Real.log_pow 3 (log 3 n), Real.log_three_gt_d9, Nat.cast_nonneg (α := ℝ) (log 3 n)]
  rw [Real.rpow_natCast]
  calc ((b' - b : ℕ) : ℝ) ≤ ((log 3 n ^ C : ℕ) : ℝ) := cast_le.mpr hle
    _ = (log 3 n : ℝ) ^ C := cast_pow _ _
    _ ≤ Real.log n ^ C := pow_le_pow_left₀ (cast_nonneg _) hk C

