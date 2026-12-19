import OMAStatements.S_mo_440810

open PowerSeries
open OMA.S_mo_440810
theorem OMA.solution : type_of% @OMA.S_mo_440810.main := by
  let x : A := Polynomial.X
  let i := algebraMap A B
  obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := B) x
  refine ⟨mk (fun k => (↑(u⁻¹) : B) ^ k), ?_⟩
  intro n f h
  have e := congrArg (coeff (n+1)) h
  simp only [coeff_C_mul, coeff_mk, res, coeff_map] at e
  rw [map_pow] at e
  change i x ^ n * (↑(u⁻¹) : B) ^ (n+1) = i _ at e
  rw [← hu, pow_succ, ← mul_assoc, ← mul_pow] at e
  simp only [Units.mul_inv, one_pow, one_mul] at e
  have he : i (x * coeff (n+1) f) = i 1 := by
    rw [map_mul, ← e, ← hu, map_one, Units.mul_inv]
  have hinj : Function.Injective i := IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors (show x ≠ 0 from Polynomial.X_ne_zero))
  simpa [x] using congrArg (Polynomial.eval 0) (hinj he)