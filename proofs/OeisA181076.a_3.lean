import FormalConjectures.OEIS.«181076»

/-! Evaluate the finite coefficient sum after excluding higher powers. -/

open PowerSeries OeisA181076 Finset

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OeisA181076.a_3 := by
  erw [a, coeff_subst' ⟨1, rfl⟩,
    finsum_eq_sum_of_support_subset _ (s := {0, 1, 2, 3}) ?_] <;>
    (try rintro (_ | _ | _ | _ | d) h) <;>
    simp [pow_succ, coeff_mul, Nat.antidiagonal_succ, hannaLog] at *
  decide +kernel
