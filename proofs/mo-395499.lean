import OMAStatements.S_mo_395499

open OMA.S_mo_395499

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_395499.main) := by
  rintro ⟨c, hc⟩
  have h := (hc 2 1 (Equiv.swap 0 1)).1
  have htop : intrinsic ((1 : Equiv.Perm (Fin 2)).permMatrix ℝ)
      ((Equiv.swap (0 : Fin 2) 1).permMatrix ℝ) = ⊤ := by
    unfold intrinsic
    apply iInf_eq_top.mpr
    rintro ⟨f, hcont, h0, h1, horth⟩
    exfalso
    have hdc : ContinuousOn (fun t => (f t).det) (Set.Icc 0 1) :=
      (show Continuous fun A : Matrix (Fin 2) (Fin 2) ℝ => A.det from
        continuous_id.matrix_det).comp_continuousOn hcont
    have hd0 : (f 0).det = 1 := by rw [h0, Matrix.det_permutation]; simp
    have hd1 : (f 1).det = -1 := by
      rw [h1, Matrix.det_permutation, Equiv.Perm.sign_swap (by decide)]; simp
    obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' zero_le_one hdc
      (show (0:ℝ) ∈ Set.Icc ((f 1).det) ((f 0).det) by rw [hd0, hd1]; norm_num)
    have := congrArg Matrix.det (horth t ht)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    simp only at hzero
    rw [hzero] at this
    norm_num at this
  rw [htop, top_le_iff] at h
  exact ENNReal.natCast_ne_top _ h
