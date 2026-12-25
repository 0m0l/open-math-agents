import OMAStatements.S_mo_383475

open OMA.S_mo_383475

theorem OMA.solution : type_of% @OMA.S_mo_383475.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp V _ _ ω F h u v α β hu hv ha hb
    have he := h u v
    rw [hu, hv] at he
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at he
    have hne : α * β ≠ (p : ℚ_[p]) := by
      intro heq
      have hn := congrArg norm heq
      rw [norm_mul, ha, hb, mul_one, Padic.norm_p] at hn
      have hp' : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
      have hh := inv_lt_one_of_one_lt₀ hp'
      linarith
    have hz : (α * β - (p : ℚ_[p])) * ω u v = 0 := by
      rw [sub_mul, mul_assoc, mul_left_comm α β, he, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
  · intro K V _ _ _ _ ω hn W hi
    let f : V →ₗ[K] Module.Dual K V := ω.flip
    have hf : Function.Injective f := LinearMap.ker_eq_bot.mp (by
      rw [Submodule.eq_bot_iff]
      intro v hv
      exact hn v (fun w => LinearMap.congr_fun (LinearMap.mem_ker.mp hv) w))
    let g : W →ₗ[K] W.dualAnnihilator :=
      (f.comp W.subtype).codRestrict W.dualAnnihilator (fun v => by
        apply (W.mem_dualAnnihilator _).2
        intro w hw
        exact hi w hw v v.property)
    have hg : Function.Injective g := fun a b h =>
      Subtype.ext (hf (congrArg Subtype.val h))
    have hle := LinearMap.finrank_le_finrank_of_injective hg
    have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    omega
  · intro K _
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [J4, Matrix.transpose_apply]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [J4, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
    · simp [J4, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      rfl
    · intro u v hu₂ hu₃ hv₂ hv₃
      simp [J4, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, hu₂, hu₃, hv₂, hv₃]
  · intro g h
    omega
