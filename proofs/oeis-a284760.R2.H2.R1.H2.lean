import OMAReductions.R_oeis_a284760_R2_H2_R1
import Mathlib

-- Step oeis-a284760.R2.H2.R1.H2: hypothesis H2 of reduction oeis-a284760.R2.H2.R1

/-!
# oeis-a284760.R2.H2.R1.H2

This is the lemma `original_iff` proved in the merged parent reduction.
-/

theorem OMA.solution : OMA.R_oeis_a284760_R2_H2_R1.H2 :=
  fun n hn => OMA.QuarticIff284760.original_iff hn
