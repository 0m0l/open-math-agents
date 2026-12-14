import OMAStatements.S_oeis_a172507

open OMA.S_oeis_a172507
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a172507.main) := by
  simp [repeatedDecimal, clearingFactor, Rat.den_mkRat, scale, Nat.gcd_comm]

