import OMAStatements.S_mo_379113

theorem OMA.solution : type_of% @OMA.S_mo_379113.main := by
  intro ξ
  have hnorm : ∀ x : ℝ, ‖Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))‖ = 1 := by
    intro x
    have hmul : Complex.I * (ξ : ℂ) * (x : ℂ) = ((ξ * x : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hmul]
    exact Complex.norm_exp_ofReal_mul_I (ξ * x)
  refine ⟨hnorm, ?_⟩
  intro htend
  have hev : ∀ᶠ x : ℝ in Filter.cocompact ℝ,
      dist (Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))) 0 < (1 : ℝ) / 2 :=
    Metric.tendsto_nhds.mp htend (1 / 2) (by norm_num)
  rw [Filter.eventually_iff, Filter.mem_cocompact] at hev
  rcases hev with ⟨K, hK, hsub⟩
  rcases hK.bddAbove with ⟨R, hR⟩
  have hnotmem : R + 1 ∉ K := by
    intro hmem
    have hle : R + 1 ≤ R := hR hmem
    linarith
  have hlt : dist (Complex.exp (Complex.I * (ξ : ℂ) * ((R + 1 : ℝ) : ℂ))) 0 < 1 / 2 :=
    hsub hnotmem
  rw [dist_zero_right, hnorm (R + 1)] at hlt
  linarith
