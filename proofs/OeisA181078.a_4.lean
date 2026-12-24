import FormalConjectures.OEIS.«181078»

open PowerSeries OeisA181078

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OeisA181078.a_4 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset _ (s := {0,1,2,3,4}) ?_] <;>
    (try rintro (_|_|_|_|_|d) h) <;>
    simp [pow_succ, coeff_mul, Finset.Nat.antidiagonal_succ, hannaLog] at * <;> decide +kernel
