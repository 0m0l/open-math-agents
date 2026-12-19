import OMAStatements.S_mo_308040

open OMA.S_mo_308040

theorem OMA.solution : type_of% @OMA.S_mo_308040.main := by
  intro n T hT μ _ hμ p C hC hint hbd
  have harea : 0 < area n := by
    unfold area
    have h1 : 0 < ((n : ℝ) + 1) / 2 := by positivity
    exact div_pos (mul_pos two_pos (Real.rpow_pos_of_pos Real.pi_pos _))
      (Real.Gamma_pos_of_pos h1)
  obtain ⟨x⟩ : Nonempty (RoundSphere n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : μ.real Set.univ = 0 := by simp [Set.univ_eq_empty_iff.mpr h]
    linarith
  have key : ∀ t ∈ Set.Ioo 0 T, t ^ ((n : ℝ) / 2) / area n ≤ C := by
    intro t ht
    have htp : 0 < t := ht.1
    obtain ⟨hi, h1⟩ := hint t ht x
    have hc : 0 ≤ C * t ^ (-(n : ℝ) / 2) := mul_nonneg hC (Real.rpow_nonneg htp.le _)
    have hle : ∀ y, p t x y ≤ C * t ^ (-(n : ℝ) / 2) := by
      intro y
      refine (hbd t ht x y).trans ?_
      calc _ ≤ C * t ^ (-(n : ℝ) / 2) * 1 := by
            apply mul_le_mul_of_nonneg_left _ hc
            rw [Real.exp_le_one_iff]
            apply div_nonpos_of_nonpos_of_nonneg
            · exact neg_nonpos.mpr (sq_nonneg _)
            · positivity
        _ = _ := mul_one _
    have hI := MeasureTheory.integral_mono hi
      (MeasureTheory.integrable_const (C * t ^ (-(n : ℝ) / 2))) hle
    rw [h1, MeasureTheory.integral_const, hμ, smul_eq_mul] at hI
    have hpow : t ^ (-(n : ℝ) / 2) * t ^ ((n : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add htp, show -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    rw [div_le_iff₀ harea]
    calc t ^ ((n : ℝ) / 2) = 1 * t ^ ((n : ℝ) / 2) := (one_mul _).symm
      _ ≤ (area n * (C * t ^ (-(n : ℝ) / 2))) * t ^ ((n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hI (Real.rpow_nonneg htp.le _)
      _ = C * area n := by linear_combination (area n * C) * hpow
  have hcont : Filter.Tendsto (fun t : ℝ => t ^ ((n : ℝ) / 2) / area n)
      (nhdsWithin T (Set.Iio T)) (nhds (T ^ ((n : ℝ) / 2) / area n)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    exact ((Real.continuousAt_rpow_const T _ (Or.inl hT.ne')).div_const _).tendsto
  exact le_of_tendsto hcont (Filter.eventually_of_mem (Ioo_mem_nhdsLT hT) key)
