import FormalConjectures.OEIS.«181082»

open OeisA181082 PowerSeries Finset

theorem OMA.solution : type_of% @OeisA181082.a_2 := by
  rw [a, hannaExp, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset _ (s := {0,1,2}) ?_]
  all_goals try rintro (_ | _ | _ | d) h
  all_goals norm_num [Function.mem_support, pow_succ, coeff_mul, Nat.antidiagonal_succ,
    hannaLog, sum_Icc_succ_top] at *
