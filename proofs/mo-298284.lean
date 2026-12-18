import OMAStatements.S_mo_298284
import Mathlib

/-!
Product rule with `d/ds c^s = c^s log c` at `s = 0`, where `c^0 = 1`. For the second part, `log c ≠ 0`
when `c ≠ 1`, so `f 0 * log c ≠ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_298284.main := by
  intro c f d hc hf
  refine ⟨?_, fun hc1 hf0 h => ?_⟩
  · have hcd := (Real.hasStrictDerivAt_const_rpow hc 0).hasDerivAt
    exact (hf.mul hcd).congr_deriv (by rw [Real.rpow_zero]; ring)
  · have hne := mul_ne_zero hf0 (Real.log_ne_zero_of_pos_of_ne_one hc hc1)
    apply hne
    linarith
