import FormalConjectures.OEIS.«181078»

/-! The substituted series has zero constant coefficient, so only its first four powers contribute. -/

open PowerSeries OeisA181078 Finset

theorem OMA.solution : type_of% @OeisA181078.a_3 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset _ (s := {0, 1, 2, 3})] <;>
    (try rintro (_ | _ | _ | _ | d) h) <;>
    simp [pow_succ, coeff_mul, Nat.antidiagonal_succ] at * <;>
    simp [hannaLog] at *
  decide +kernel
