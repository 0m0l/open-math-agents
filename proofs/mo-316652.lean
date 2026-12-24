import OMAStatements.S_mo_316652

theorem OMA.solution : type_of% @OMA.S_mo_316652.main := by
  constructor
  · intro V _ _ D γ hanti hinv μ v hv hDv
    refine ⟨fun h => hv ?_, ?_⟩
    · simpa [h] using (LinearMap.congr_fun hinv v).symm
    · simpa [hDv] using LinearMap.congr_fun hanti v
  · intro A _ _ D γ hanti hinv
    have h3 (x : A) : γ * (γ * x) = x := by rw [← mul_assoc, hinv, one_mul]
    have key (μ : ℂ) (h : IsUnit (algebraMap ℂ A (-μ) - D)) : IsUnit (algebraMap ℂ A μ - D) := by
      have hγ : IsUnit γ := ⟨⟨γ, γ, hinv, hinv⟩, rfl⟩
      convert (hγ.mul h.neg).mul hγ using 1
      simp [Algebra.algebraMap_eq_smul_one, add_mul, mul_add, mul_assoc, hanti, h3, hinv]
      abel
    intro μ
    rw [spectrum.mem_iff, spectrum.mem_iff]
    exact not_congr ⟨fun h => key _ (by rwa [neg_neg]), key μ⟩
