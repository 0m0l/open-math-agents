import OMAStatements.S_oeis_a321487
import Mathlib

-- Problem: oeis-a321487
-- Upstream: https://oeis.org/A321487
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_oeis_a321487.main := by
  refine ⟨275, by norm_num, ?_, ?_⟩
  · rw [Finset.sum_Ico_eq_sum_range]
    decide +kernel
  · unfold OMA.S_oeis_a321487.IsSemiprime
    simp [Nat.primeFactorsList_ofNat]
