import OMAReductions.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1
import Mathlib

-- Step Erdos560.erdos_560.variants.conlon_fox_wigderson.R1.H2.R1.H1: hypothesis H1 of reduction Erdos560.erdos_560.variants.conlon_fox_wigderson.R1.H2.R1

/-!
# Erdos560.erdos_560.variants.conlon_fox_wigderson.R1.H2.R1.H1

Bridge: an eventual bound `n ^ 3 * 2 ^ n ≤ C * R n` in `ℕ` is a big-O bound with constant `C`.
-/

open Filter Asymptotics SimpleGraph in
theorem OMA.solution : OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1.H1 := by
  rintro ⟨C, N, -, h⟩
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast h n hn
