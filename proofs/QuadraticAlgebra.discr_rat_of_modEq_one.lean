import FormalConjectures.Wikipedia.WallSunSun

/-! # Quadratic discriminant via an integral coordinate matrix
Original proof: @steveDOTdigital. Previous simplification: @Ciphore.
Further simplified by inlining the trace and integrality steps and computing the discriminant directly. -/

open QuadraticAlgebra NumberField Polynomial

theorem OMA.solution : type_of% @QuadraticAlgebra.discr_rat_of_modEq_one := by
  intro d _ _ hd
  let w : QuadraticAlgebra ℚ (d : ℚ) 0 := ⟨1 / 2, 1 / 2⟩
  have tr (x : QuadraticAlgebra ℚ (d : ℚ) 0) : Algebra.trace ℚ _ x = 2 * x.re := by
    rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis _ _), Matrix.trace_fin_two]
    simp [Algebra.leftMulMatrix_eq_repr_mul, QuadraticAlgebra.basis]
    ring
  have hw : IsIntegral ℤ w := by
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hd
    refine ⟨X ^ 2 - X + C t, by monicity!, ?_⟩
    have htQ : (1 : ℚ) - d = 4 * t := by exact_mod_cast ht
    change aeval w (X ^ 2 - X + C t) = 0
    simp only [map_add, map_sub, map_pow, aeval_X, aeval_C]
    ext <;> norm_num [w, pow_two]
    linarith
  let b := (RingOfIntegers.basis (QuadraticAlgebra ℚ (d : ℚ) 0)).reindex
    ((integralBasis (QuadraticAlgebra ℚ (d : ℚ) 0)).indexEquiv (QuadraticAlgebra.basis (d : ℚ) 0))
  let v : Fin 2 → 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) := ![1, ⟨w, hw⟩]
  have hv : Algebra.discr ℤ v = d := by
    apply Int.cast_injective (α := ℚ)
    simp only [Algebra.discr_def, Matrix.det_fin_two, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply, Int.cast_sub, Int.cast_mul, Algebra.coe_trace_int,
      (algebraMap (𝓞 _) _).map_mul]
    simp [tr, v, w]
    ring
  have h := Algebra.discr_of_matrix_vecMul b (b.toMatrix v)
  rw [b.toMatrix_map_vecMul v, hv, NumberField.discr_eq_discr] at h
  have hu : IsUnit (b.toMatrix v).det := (Fact.out : Squarefree d) _ ⟨_, by simpa [pow_two] using h⟩
  simpa [pow_two, Int.isUnit_mul_self hu] using h.symm
