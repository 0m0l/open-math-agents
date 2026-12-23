import OMAReductions.R_oeis_a086469_R1_H1_R1
import Mathlib

-- Step oeis-a086469.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a086469.R1.H1.R1

/-!
# oeis-a086469.R1.H1.R1.H2

This is the lemma `Murthy.single_three` proved in the merged parent reduction
`reductions/oeis-a086469.R1.lean`.
-/

theorem OMA.solution : OMA.R_oeis_a086469_R1_H1_R1.H2 :=
  fun hn hs h => Murthy.single_three hn hs h
