import OMAStatements.S_mo_267503
import Mathlib

/-!
The first series is a shift of the p-series with p = 2. The terms of the second
series tend to 1, not to 0, so it cannot be summable.
-/

theorem OMA.solution : type_of% @OMA.S_mo_267503.main := by
  refine ⟨?_, fun h => ?_⟩
  · have h2 := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    refine h2.congr (fun n => ?_)
    simp only [Nat.cast_add, Nat.cast_one, div_pow, one_pow]
  · exact one_ne_zero (tendsto_nhds_unique (by simpa using (tendsto_natCast_div_add_atTop (1:ℝ)).pow 2) h.tendsto_atTop_zero)
