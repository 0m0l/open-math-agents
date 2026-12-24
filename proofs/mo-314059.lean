import OMAStatements.S_mo_314059

theorem OMA.solution : type_of% @OMA.S_mo_314059.main := by
  intro n R _ D E hd hc s a p nabla
  refine ⟨?_, rfl, ?_⟩
  · funext i
    simp only [nabla, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hd]
  · funext i
    simp only [nabla, Pi.sub_apply, Pi.zero_apply]
    rw [hc (s i), sub_self]
