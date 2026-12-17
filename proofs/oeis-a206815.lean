import OMAStatements.S_oeis_a206815
import Mathlib

-- Problem: oeis-a206815
-- Upstream: https://oeis.org/A206815
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux206815
open OMA.S_oeis_a206815

theorem cb (n k : ℕ) : n.choose k = n.descFactorial k / k.factorial :=
  Nat.choose_eq_descFactorial_div_factorial n k

theorem key : binomialSolutions 20 = 8 := by
  unfold binomialSolutions
  simp only [cb]
  decide

end OMA.Aux206815

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a206815.main) := by
  intro h
  have h2 := (h 20 (by norm_num)).2
  rw [OMA.Aux206815.key] at h2
  simp at h2
