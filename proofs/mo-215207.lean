import OMAStatements.S_mo_215207

open OMA.S_mo_215207 PowerSeries

private theorem first_subst (f h : ℂ⟦X⟧) (hh : constantCoeff h = 0) :
    coeff 1 (f.subst h) = coeff 1 f * coeff 1 h := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hh), finsum_eq_single _ 1]
  · simp [smul_eq_mul]
  · intro n hn
    rw [coeff_one_pow, hh]
    rcases n with _ | _ | n
    · simp
    · exact (hn rfl).elim
    · simp

private theorem zero_subst (f h : ℂ⟦X⟧) (hh : constantCoeff h = 0) :
    constantCoeff (f.subst h) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' (HasSubst.of_constantCoeff_zero' hh),
    finsum_eq_single _ 0]
  · simp
  · intro n hn
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, hh, zero_pow hn, smul_zero]

private noncomputable def cbeta (h : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  C ((Real.log ‖coeff 1 h‖ : ℝ) : ℂ)

theorem OMA.solution : type_of% @OMA.S_mo_215207.main := by
  refine ⟨cbeta, ?_, ?_⟩
  · intro h1 h2 hh1 hh2
    unfold cbeta
    rw [first_subst _ _ hh1.1, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hh2.2)
      (norm_ne_zero_iff.mpr hh1.2), Complex.ofReal_add, map_add, subst_C]
    exact add_comm _ _
  · intro l c g
    by_cases hc : c = 0
    · let h : ℂ⟦X⟧ := (2 : ℂ) • X
      have h0 : constantCoeff h = 0 := by simp [h]
      have h1 : coeff 1 h = 2 := by simp [h]
      refine ⟨h, ⟨h0, by rw [h1]; norm_num⟩, ?_⟩
      intro he
      have e := congrArg (constantCoeff (R := ℂ)) he
      simp [cbeta, hc, zero_subst _ _ h0, h1] at e
      exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne' (by exact_mod_cast e)
    · let h : ℂ⟦X⟧ := X + X ^ 2
      have h0 : constantCoeff h = 0 := by simp [h]
      have h1 : coeff 1 h = 1 := by simp [h, coeff_X_pow]
      have h2 : coeff 2 h = 1 := by simp [h, coeff_X, coeff_X_pow]
      have q0 : constantCoeff (normQuot h - 1) = 0 := by
        simp [normQuot, constantCoeff_mk, h1]
      have q1 : coeff 1 (normQuot h - 1) = 1 := by
        simp [normQuot, h1, h2, coeff_one]
      have a1 : coeff 1 (askerCocycle l h) = 1 := by
        simp [askerCocycle, logOf_eq, first_subst _ _ q0, q1, coeff_one_log]
      refine ⟨h, ⟨h0, by rw [h1]; exact one_ne_zero⟩, ?_⟩
      intro he
      have e := congrArg (coeff (R := ℂ) 1) he
      simp [cbeta, a1, first_subst _ _ h0, h1] at e
      exact hc e.symm
