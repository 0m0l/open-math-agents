import OMAStatements.S_mo_244741

open OMA.S_mo_244741

theorem OMA.solution : type_of% @OMA.S_mo_244741.main := by
  let f : SL2Z →* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) :=
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3))
  let H := f.ker
  let C := Subgroup.center SL2Z
  have hH : H.FiniteIndex := by
    dsimp [H]
    infer_instance
  have hc : (-1 : SL2Z) ∈ C := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    rw [mul_neg, mul_one, neg_mul, one_mul]
  have hn : (-1 : SL2Z) ∉ H := by
    intro h
    change f (-1) = 1 at h
    have hh := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) => A.val 0 0) h
    norm_num [f, Matrix.SpecialLinearGroup.map_apply_coe, Matrix.one_apply] at hh
    exact (show (-1 : ZMod 3) ≠ 1 by decide) hh
  refine ⟨H ⊔ C, H, Subgroup.finiteIndex_of_le le_sup_left, hH, ?_, (show C ≤ H ⊔ C from le_sup_right) hc, hn, ?_⟩
  · change (H ⊔ C).map (QuotientGroup.mk' C) = H.map (QuotientGroup.mk' C)
    have hbot : C.map (QuotientGroup.mk' C) = ⊥ := by
      rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    rw [Subgroup.map_sup, hbot, sup_bot_eq]
  · intro g he
    apply hn
    rw [← he]
    apply Subgroup.mem_map.mpr
    refine ⟨-1, (show C ≤ H ⊔ C from le_sup_right) hc, ?_⟩
    change MulAut.conj g (-1) = -1
    rw [MulAut.conj_apply, mul_neg, mul_one, neg_mul, mul_inv_cancel]
