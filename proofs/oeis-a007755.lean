import OMAStatements.S_oeis_a007755
open Nat OMA.S_oeis_a007755
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a007755.main) := by
  exact fun h => absurd (h 13 (by decide) 2329
    (by unfold starts; simp only [funext totient_eq_div_primeFactors_mul]; decide +kernel)) (by decide)
