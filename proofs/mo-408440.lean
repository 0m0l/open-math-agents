import OMAStatements.S_mo_408440
import Mathlib
open OMA.S_mo_408440 Real
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408440.main) := by
  intro h
  refine Nat.Primes.not_summable_one_div (((h 0 0 1 1 one_pos le_rfl).mul_left (exp 1 / log 2)).of_nonneg_of_le (fun p => by positivity) fun p => ?_)
  have : (2 : ℝ) ≤ p := by exact_mod_cast p.2.two_le
  simp [orbitSize, Function.iterate_fixed]
  field_simp
  exact log_le_log two_pos this
