import OMAReductions.R_oeis_a392116_R1_H2_R1
import Mathlib

/-! Each `k ≤ 17` is settled by an explicit witness; primality is checked by `norm_num`. -/

theorem OMA.solution : OMA.R_oeis_a392116_R1_H2_R1.H1 := by
  intro k h0 hN
  interval_cases k <;> [use 113; use 1669; use 1327; use 15683; use 35617; use 89689; use 404597;
    use 461717; use 1100977; use 1388483; use 492113; use 6752623; use 6958667; use 11981443;
    use 4652353; use 20285099; use 52721113] <;>
  refine ⟨by norm_num, by norm_num, by norm_num, fun q _ _ => ?_⟩ <;> interval_cases q <;> norm_num
