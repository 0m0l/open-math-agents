import FormalConjectures.OEIS.«183129»

/-! The logarithm has zero constant term, so its d-th power is divisible by Xᵈ.
The fourth coefficient of the exponential therefore uses only exponents zero through four. -/

open PowerSeries OeisA183129

theorem OMA.solution : type_of% @OeisA183129.a_4 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset _ (s := {0, 1, 2, 3, 4}) ?_]
  · simp [pow_succ, coeff_mul, hannaLog]
    decide +kernel
  · rw [eq_X_mul_shift_add_const (hannaLog _)]
    simp [hannaLog, mul_pow, coeff_X_pow_mul']
    grind
