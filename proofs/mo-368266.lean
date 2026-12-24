import OMAStatements.S_mo_368266

open OMA.S_mo_368266

theorem OMA.solution : type_of% @OMA.S_mo_368266.main := by
  intro n g
  refine ⟨(Matrix.mem_unitaryGroup_iff.mp g.property),
    (Matrix.mem_unitaryGroup_iff'.mp g.property), (Unitary.toUnits g).isUnit, ?_⟩
  have h := Unitary.mul_star_self_of_mem (Matrix.det_of_mem_unitary g.property)
  have hnorm := congrArg (fun z : ℂ => ‖z‖) h
  rw [norm_mul, Complex.star_def, Complex.norm_conj, norm_one] at hnorm
  apply (mul_self_inj_of_nonneg (norm_nonneg _) zero_le_one).mp
  simpa only [one_mul] using hnorm
