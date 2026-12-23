import OMAStatements.S_oeis_a195205
open OMA.S_oeis_a195205 PowerSeries
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a195205.main) := by
  intro h
  obtain ⟨N, b⟩ := h 1
  have e := b (N + 1) (by omega)
  have a : c 0 • (X : (Polynomial ℤ)⟦X⟧) = X ^ 2 * 3 := by
    simp [c, Algebra.smul_def, map_mul, map_ofNat, algebraMap_apply']; ring
  simp [cf, a] at e
  set d := 1 - X ^ 2 * 3 * cf N 1
  set φ := invOfUnit d 1
  rw [show φ = 1 + X ^ 2 * (3 * cf N 1 * φ) by linear_combination mul_invOfUnit d 1 (by simp [d])] at e
  simp [map_add, coeff_X_pow_mul', coeff_one, P] at e
  norm_num at e
