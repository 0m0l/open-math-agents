import FormalConjectures.OEIS.«183129»

/-! The degree-four coefficient only depends on powers of the logarithm through degree four. -/

open PowerSeries OeisA183129

theorem OMA.solution : type_of% @OeisA183129.a_4 := by
  erw [a, coeff_subst' ⟨1, rfl⟩,
    finsum_eq_sum_of_support_subset _ (s := {0, 1, 2, 3, 4}) fun d ↦ Not.imp_symm fun h ↦ by
      simp [X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 rfl : X ∣ hannaLog _) d) 4 (by simp at h; omega)]]
  simp [pow_succ, coeff_mul, hannaLog]
  decide +kernel
