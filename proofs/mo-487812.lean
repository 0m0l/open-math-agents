import OMAStatements.S_mo_487812

theorem OMA.solution : type_of% @OMA.S_mo_487812.main := by
  intro k V F G _ _ _ _ _ _ ρ σ I q _ hI hcompat g x hx
  subst hI
  have hcomm :
      q.comp (TensorAlgebra.lift k ((TensorAlgebra.ι k).comp (ρ g))) =
        (σ g).toAlgHom.comp q := by
    apply TensorAlgebra.hom_ext
    ext v
    simpa using (hcompat g v).symm
  rw [TwoSidedIdeal.mem_ker] at hx ⊢
  simpa only [AlgHom.comp_apply, hx, map_zero] using AlgHom.congr_fun hcomm x
