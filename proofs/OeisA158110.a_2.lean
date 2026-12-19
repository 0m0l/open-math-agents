import FormalConjectures.OEIS.«158110»

/-! The first two coefficients of Hanna's logarithm are 2 and 128, so the quadratic
coefficient of its exponential is 128 + 2² / 2 = 130.
The finite sum specializes the argument in the project's proof of OeisA181076.a_2. -/

open PowerSeries OeisA158110 Finset

theorem OMA.solution : type_of% @OeisA158110.a_2 := by
  rw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset _ (s := {1, 2}) ?_] <;>
    (try rintro (_|_|_|k) h) <;>
    norm_num [pow_succ, coeff_mul, Nat.antidiagonal_succ, logSeries] at *
