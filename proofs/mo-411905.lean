import OMAStatements.S_mo_411905

open OMA.S_mo_411905

theorem OMA.solution : type_of% @OMA.S_mo_411905.main := by
  refine ⟨?_, ?_⟩
  · rintro n A - ⟨w, hw, hdom⟩ μ hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv0 : v ≠ 0 := hv.2
    have heq : ∀ i, ∑ j, (A i j : ℂ) * v j = μ * v i := by
      intro i
      have := congrFun (Module.End.mem_eigenspace_iff.mp hv.1) i
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using this
    obtain ⟨j0, hj0⟩ : ∃ j, v j ≠ 0 := by
      by_contra h; push_neg at h; exact hv0 (funext h)
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖ / w j)
      ⟨j0, Finset.mem_univ _⟩
    have hwi := hw i
    have hvi : 0 < ‖v i‖ := by
      have h1 : 0 < ‖v j0‖ / w j0 := div_pos (norm_pos_iff.mpr hj0) (hw j0)
      have h2 := hi j0 (Finset.mem_univ _)
      have h3 : 0 < ‖v i‖ / w i := lt_of_lt_of_le h1 h2
      exact (div_pos_iff_of_pos_right hwi).mp h3
    set r := ‖v i‖ / w i with hr
    have hvj : ∀ j, ‖v j‖ ≤ r * w j := by
      intro j
      have := hi j (Finset.mem_univ _)
      rw [div_le_iff₀ (hw j)] at this
      exact this
    have hsplit : (μ - A i i) * v i = ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * v j := by
      rw [sub_mul, ← heq i, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    have hbound : ‖μ - A i i‖ * ‖v i‖ ≤ r * ∑ j ∈ Finset.univ.erase i, |A i j| * w j := by
      rw [← norm_mul, hsplit, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := hvj j
      have ha := abs_nonneg (A i j)
      nlinarith
    have hlt : r * ∑ j ∈ Finset.univ.erase i, |A i j| * w j < r * (A i i * w i) :=
      mul_lt_mul_of_pos_left (hdom i) (div_pos hvi hwi)
    have hrw : r * (A i i * w i) = A i i * ‖v i‖ := by
      rw [hr]; field_simp
    have hfin : ‖μ - A i i‖ < A i i := by
      have := lt_of_le_of_lt hbound (hlt.trans_eq hrw)
      exact lt_of_mul_lt_mul_right this hvi.le
    have hre : (μ - A i i).re ≥ -‖μ - A i i‖ := by
      have := Complex.abs_re_le_norm (μ - A i i)
      have := neg_abs_le (μ - A i i).re
      linarith
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    linarith
  · refine ⟨!![1, 2; 2, 10], ?_, ?_, ⟨0, ?_⟩, ![3, 1], ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · intro i; fin_cases i <;> simp
    · simp [rowRadius, Finset.sum_erase_eq_sub, Fin.sum_univ_two]
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;>
        simp [Finset.sum_erase_eq_sub, Fin.sum_univ_two] <;> norm_num
