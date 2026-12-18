import OMAStatements.S_mo_239166
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_239166.main := by
  intro a
  rw [show Nat.divisors 6 = {1, 2, 3, 6} from by decide]
  simp [Finset.sum_range_succ]
  ring
