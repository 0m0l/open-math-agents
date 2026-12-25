import OMAStatements.S_mo_211581

open OMA.S_mo_211581

theorem OMA.solution : type_of% @OMA.S_mo_211581.main := by
  have det (t : ℝ) : (shearE t).det = 1 := by
    simp [Matrix.det_fin_two, shearE]
  have zero : shearE 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shearE, Matrix.one_apply]
  have add (s t : ℝ) : shearE (s + t) = shearE s * shearE t := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shearE, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have tr (t : ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) :
      (shearE t * γ).trace = γ.trace + t * γ 1 0 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, shearE]
    ring
  have dtr (γ : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
      HasDerivAt (fun τ : ℝ => (shearE τ * γ).trace) (γ 1 0) t := by
    simp_rw [tr]
    simpa using ((hasDerivAt_id t).mul_const (γ 1 0)).const_add γ.trace
  have hcos (s t : ℝ) :
      HasDerivAt (twistTrace s) (2 * Real.cosh s * Real.sinh t) t :=
    (Real.hasDerivAt_cosh t).const_mul _
  refine ⟨?_, ?_, ?_⟩
  · intro s t γ
    refine ⟨det t, zero, add s t, ?_, ?_, tr t γ, (dtr γ 0).deriv, ?_⟩
    · have h := Matrix.mul_nonsing_inv (A := shearE t) (by simp [det])
      calc
        shearE (-t) = shearE (-t) * 1 := by simp
        _ = shearE (-t) * (shearE t * (shearE t)⁻¹) := by rw [h]
        _ = (shearE t)⁻¹ := by rw [← mul_assoc, ← add, neg_add_cancel, zero, one_mul]
    · change deriv (fun τ : ℝ => -τ) 0 = -deriv (fun τ : ℝ => τ) 0
      change deriv (-id : ℝ → ℝ) 0 = -deriv (id : ℝ → ℝ) 0
      rw [(hasDerivAt_id (0 : ℝ)).neg.deriv, (hasDerivAt_id (0 : ℝ)).deriv]
    · rw [(dtr γ 0).deriv]
      simpa [Function.comp_def] using ((dtr γ (-0)).comp 0 (hasDerivAt_id (0 : ℝ)).neg).deriv
  · intro m θ
    refine ⟨by simp [Real.cos_pi_sub, Finset.sum_neg_distrib], Real.cos_pi_div_two,
      Real.cos_pi_div_three, ?_⟩
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  · intro s t
    have hs : 0 < 2 * Real.cosh s := by positivity
    refine ⟨by simp [twistTrace, Real.cosh_neg], ?_, ?_, ?_, ?_⟩
    · simpa [twistTrace] using mul_le_mul_of_nonneg_left (Real.one_le_cosh t) hs.le
    · intro ht
      have h : 1 < Real.cosh t := Real.one_lt_cosh.mpr ht
      simpa [twistTrace] using mul_lt_mul_of_pos_left h hs
    · simp_rw [(hcos s _).deriv]
      exact ((Real.hasDerivAt_sinh t).const_mul (2 * Real.cosh s)).deriv
    · exact mul_pos hs (Real.cosh_pos t)
