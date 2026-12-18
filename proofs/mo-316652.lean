import OMAStatements.S_mo_316652

theorem OMA.solution : type_of% @OMA.S_mo_316652.main := by
  constructor
  · intro V _ _ D γ hanti hinv μ v hv hDv
    constructor
    · intro hγv
      apply hv
      have h1 : (γ.comp γ) v = v := by rw [hinv]; rfl
      rw [LinearMap.comp_apply, hγv, map_zero] at h1
      exact h1.symm
    · have h1 : (D.comp γ) v = -(γ.comp D) v := congrArg (fun f => f v) hanti
      simp only [LinearMap.comp_apply, hDv, map_smul] at h1
      rw [neg_smul]
      exact h1
  · intro A _ _ D γ hanti hinv
    have hconj : ∀ μ : ℂ,
        γ * (algebraMap ℂ A μ - D) * γ = -(algebraMap ℂ A (-μ) - D) := by
      intro μ
      have hγD : γ * D = -(D * γ) := by rw [hanti, neg_neg]
      calc
        γ * (algebraMap ℂ A μ - D) * γ
            = γ * algebraMap ℂ A μ * γ - γ * D * γ := by rw [mul_sub, sub_mul]
        _ = algebraMap ℂ A μ * (γ * γ) - (-(D * γ)) * γ := by
            rw [← Algebra.commutes μ γ, mul_assoc, hγD]
        _ = algebraMap ℂ A μ * (γ * γ) + D * (γ * γ) := by
            rw [neg_mul, sub_neg_eq_add, mul_assoc]
        _ = algebraMap ℂ A μ + D := by rw [hinv, mul_one, mul_one]
        _ = -(algebraMap ℂ A (-μ) - D) := by rw [map_neg, neg_sub, sub_neg_eq_add, add_comm]
    have himp : ∀ μ : ℂ, IsUnit (algebraMap ℂ A (-μ) - D) → IsUnit (algebraMap ℂ A μ - D) := by
      intro μ ⟨u, hu⟩
      have hγu : IsUnit γ := ⟨⟨γ, γ, hinv, hinv⟩, rfl⟩
      have hneg : IsUnit (-(algebraMap ℂ A (-μ) - D)) := by
        rw [← hu]
        exact (-u).isUnit
      rw [← hconj μ] at hneg
      have hx : algebraMap ℂ A μ - D = γ * (γ * (algebraMap ℂ A μ - D) * γ) * γ := by
        rw [← mul_assoc, ← mul_assoc, hinv, one_mul, mul_assoc, hinv, mul_one]
      rw [hx]
      exact (hγu.mul hneg).mul hγu
    intro μ
    rw [spectrum.mem_iff, spectrum.mem_iff]
    constructor
    · intro h hneg
      exact h (himp μ hneg)
    · intro h hpos
      apply h
      have hpos' : IsUnit (algebraMap ℂ A (- -μ) - D) := by rwa [neg_neg]
      exact himp (-μ) hpos'
