import OMAReductions.R_Green85_green_85_R1_H1_R1
import Mathlib

-- Step Green85.green_85.R1.H1.R1.H2: hypothesis H2 of reduction Green85.green_85.R1.H1.R1

/-!
This is the lemma `grid_card_eq_rows` already proved in the merged parent reduction
`reductions/Green85.green_85.R1.lean`: the cardinality of a subset of the grid equals the sum of
its row cardinalities.
-/

theorem OMA.solution : OMA.R_Green85_green_85_R1_H1_R1.H2 :=
  fun N S hS => OMA.R_Green85_green_85_R1.D6Grid.grid_card_eq_rows N S hS
