import OMAStatements.S_mo_260467

open OMA.S_mo_260467

theorem OMA.solution : type_of% @OMA.S_mo_260467.main := by
  intro k _ n f _ m w c hc
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Polynomial k)) (S := ParameterField k) c
  choose a ha using hb
  refine ⟨(b : Polynomial k), nonZeroDivisors.ne_zero b.2, a, ?_⟩
  simp_rw [ha, Algebra.smul_def, map_mul, mul_assoc, ← Finset.mul_sum, hc, mul_one]
