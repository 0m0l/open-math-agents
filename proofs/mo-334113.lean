import OMAStatements.S_mo_334113
import Mathlib

-- MathOverflow 334113. Neighbouring grids overlap in n × n corner squares, not in single cells,
-- so the board has 4(2n+1)² - 4n² + 1 = 12n² + 16n + 5 cells; this agrees with 16n² + 16n + 1
-- only at n = 1. At n = 2 the board has 85 cells, not 97.

namespace OMA.Proof_mo_334113

open OMA.S_mo_334113

set_option maxRecDepth 100000 in
lemma card_two : (board 2).card = 85 := by decide +kernel

theorem not_main : ¬ (∀ n : ℕ, (board n).card = 16 * n ^ 2 + 16 * n + 1) := by
  intro h
  have := h 2
  rw [card_two] at this
  norm_num at this

end OMA.Proof_mo_334113

open OMA.Proof_mo_334113 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334113.main) := not_main
