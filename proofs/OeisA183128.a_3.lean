import FormalConjectures.OEIS.«183128»

open PowerSeries OeisA183128

theorem OMA.solution : type_of% @OeisA183128.a_3 := by
  erw [a, coeff_subst' ⟨1, rfl⟩,
    finsum_eq_sum_of_support_subset _ (s := {0,1,2,3}) fun d ↦ Not.imp_symm fun h ↦ by
      simp [X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 rfl : X ∣ hannaLog _) d) 3 (by grind)]]
  simp [pow_succ, coeff_mul, hannaLog]
  decide +kernel
