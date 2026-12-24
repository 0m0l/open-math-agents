import FormalConjectures.OEIS.«181076»

/-! Compute the fourth coefficient by restricting the exponential expansion to degrees zero to four.
Adapted from the existing coefficient proofs in this repository; original solve credit is retained. -/

open PowerSeries OeisA181076 Finset

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OeisA181076.a_4 := by
  erw [a, coeff_subst' ⟨1, rfl⟩,
    finsum_eq_sum_of_support_subset _ (s := {0,1,2,3,4}) ?_] <;>
    (try rintro (_|_|_|_|_|d) h) <;> simp [pow_succ, coeff_mul,
      Nat.antidiagonal_succ, hannaLog] at * <;> decide +kernel
