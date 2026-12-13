import OMAReductions.R_oeis_a000928_R1_H2_R1
import Mathlib

/-!
# Prime counting function as filtered range cardinality (oeis-a000928.R1.H2.R1.H2)

Proves `OMA.R_oeis_a000928_R1_H2_R1.H2`: `Nat.primeCounting x` equals the cardinality
of `((Finset.range (x + 1)).filter Nat.Prime)`.

Source: https://lefttosolve.com/p/oeis-a000928.R1.H2.R1.H2
-/

theorem OMA.solution : OMA.R_oeis_a000928_R1_H2_R1.H2 := by
  intro x
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
