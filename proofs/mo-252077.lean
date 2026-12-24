import OMAStatements.S_mo_252077

open OMA.S_mo_252077

theorem OMA.solution : type_of% @OMA.S_mo_252077.main := by
  let I : Matrix (Fin 2) (Fin 2) ℝ := 1
  refine ⟨fun z => z • I, continuous_id.smul continuous_const, ?_, ?_⟩
  · intro z
    refine ⟨z⁻¹ • I, ?_⟩
    by_cases hz : z = 0
    · subst z
      simp [IsMoorePenrose]
    · have h₁ : (z • I) * (z⁻¹ • I) = 1 := by
        simp [I, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz]
      have h₂ : (z⁻¹ • I) * (z • I) = 1 := by
        simp [I, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz]
      simp [IsMoorePenrose, h₁, h₂]
  · intro B hB hc
    have hentry : ContinuousAt (fun z => B z 0 0) 0 :=
      ((continuous_apply (0 : Fin 2)).continuousAt.comp
        ((continuous_apply (0 : Fin 2)).continuousAt.comp hc))
    have hcont : ContinuousAt (fun z : ℝ => z * B z 0 0) 0 :=
      continuousAt_id.mul hentry
    have heq (z : ℝ) (hz : z ≠ 0) : z * B z 0 0 = 1 := by
      have h := (hB z).1
      change (z • I) * B z * (z • I) = z • I at h
      simp only [I, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one] at h
      have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one] at he
      exact mul_left_cancel₀ hz (by simpa [mul_one] using he)
    have hzero : (0 : ℝ) ∈ closure ({0}ᶜ : Set ℝ) := by
      rw [closure_compl_singleton]
      exact Set.mem_univ _
    have h := hcont.continuousWithinAt.eq_const_of_mem_closure hzero
      (fun z hz => heq z (by simpa using hz))
    simpa using h
