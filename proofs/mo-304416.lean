import OMAStatements.S_mo_304416

open Matrix OMA.S_mo_304416

noncomputable def rotationX (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t]

noncomputable def rotationY (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos t, 0, Real.sin t; 0, 1, 0; -Real.sin t, 0, Real.cos t]

theorem rot_mem (t : ℝ) : rotationX t ∈ specialOrthogonalGroup (Fin 3) ℝ ∧
    rotationY t ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  simp only [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  all_goals try ext i j; fin_cases i <;> fin_cases j
  all_goals simp [rotationX, rotationY, mul_apply, Fin.sum_univ_three, det_fin_three] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]

theorem vecEntryTwo {R : Type*} (a b c : R) : ![a, b, c] (2 : Fin 3) = c := rfl

theorem OMA.solution : type_of% @OMA.S_mo_304416.main := by
  constructor
  · intro x axis v hx hv
    rw [area, rotationField, cross_cross_eq_smul_sub_smul,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, hx, hv]
    simp
  · refine ⟨![0, 0, 1], ![1, 0, 0], ![0, 1, 0], ?_, ?_, ?_, ?_⟩
    · norm_num [Fin.sum_univ_three, dotProduct, vecEntryTwo]
    · refine ⟨rotationX, fun t => (rot_mem t).1, ?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [rotationX]
      · apply hasDerivAt_pi.mpr
        intro i
        fin_cases i
        · simpa [rotationX, rotationField, cross_apply, mulVec, dotProduct,
            Fin.sum_univ_three] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
        · convert (Real.hasDerivAt_sin 0).neg using 1 <;>
            simp [rotationX, rotationField, cross_apply, mulVec, dotProduct,
              Fin.sum_univ_three] <;> rfl
        · simpa [rotationX, rotationField, cross_apply, mulVec, dotProduct,
            Fin.sum_univ_three] using (Real.hasDerivAt_cos 0)
    · refine ⟨rotationY, fun t => (rot_mem t).2, ?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [rotationY]
      · apply hasDerivAt_pi.mpr
        intro i
        fin_cases i
        · simpa [rotationY, rotationField, cross_apply, mulVec, dotProduct,
            Fin.sum_univ_three] using (Real.hasDerivAt_sin 0)
        · simpa [rotationY, rotationField, cross_apply, mulVec, dotProduct,
            Fin.sum_univ_three] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
        · simpa [rotationY, rotationField, cross_apply, mulVec, dotProduct,
            Fin.sum_univ_three] using (Real.hasDerivAt_cos 0)
    · norm_num [area, rotationField, cross_apply, dotProduct, Fin.sum_univ_three, vecEntryTwo]
