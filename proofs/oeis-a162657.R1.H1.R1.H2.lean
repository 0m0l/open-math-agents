import OMAReductions.R_oeis_a162657_R1_H1_R1
import Mathlib

-- Step oeis-a162657.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a162657.R1.H1.R1

/-!
# oeis-a162657.R1.H1.R1.H2

The divisor sum equals `ArithmeticFunction.sigma 1`. This is the lemma `sigma_eq` proved in the
merged parent reduction `reductions/oeis-a162657.R1.lean`.
-/

theorem OMA.solution : OMA.R_oeis_a162657_R1_H1_R1.H2 :=
  fun m => OMA.R_oeis_a162657_R1.sigma_eq m
