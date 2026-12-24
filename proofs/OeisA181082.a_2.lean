import FormalConjectures.OEIS.«181082»

/- Static candidate only. Based on the accepted @ikx94 A181082 proof and
   @science-prince's A181078 shortening. Only powers one and two can
   contribute in degree two. -/
open OeisA181082 PowerSeries Finset

theorem OMA.solution : type_of% @OeisA181082.a_2 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset (s := {1, 2})] <;>
    (try rintro (_ | _ | _ | d)) <;>
    norm_num [pow_succ, coeff_mul, Nat.antidiagonal_succ, hannaLog]
  rfl'
