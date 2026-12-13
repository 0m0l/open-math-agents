import OMAReductions.R_oeis_a129758_R1

/- The upper comparison in reduction #153038 of Rocchelli’s limit conjecture
(OEIS A129758). The defining maximum is bounded even when there is no
admissible progression. The argument applies to every partial sum. -/

open OMA.S_oeis_a129758

theorem OMA.solution : OMA.R_oeis_a129758_R1.H2 := by
  apply Filter.Eventually.of_forall
  intro N
  apply Nat.cast_le.mpr
  calc
    ∑ n ∈ Finset.Icc 3 N, a n ≤ ∑ n ∈ Finset.Icc 3 N, prime (n + 2) := by
      apply Finset.sum_le_sum
      intro n _
      calc
        a n ≤ prime n - 1 := Nat.findGreatest_le _
        _ ≤ prime n := Nat.sub_le _ _
        _ ≤ prime (n + 2) := Nat.nth_monotone Nat.infinite_setOfPred_prime
          (show n - 1 ≤ n + 2 - 1 by omega)
    _ ≤ ∑ n ∈ Finset.Icc 1 N, prime (n + 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by decide))
        (fun _ _ _ => Nat.zero_le _)
