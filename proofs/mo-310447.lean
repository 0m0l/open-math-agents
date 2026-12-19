import OMAStatements.S_mo_310447

open OMA.S_mo_310447

theorem OMA.solution : type_of% @OMA.S_mo_310447.main := by
  intro k G V _ _ _ _ _ _
  refine ⟨{
    toFun := fun f => ⟨f.1 1, fun g => f.2 g 1⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun v =>
      ⟨{ toFun := fun c => c • v.1
         map_add' := fun a b => add_smul a b v.1
         map_smul' := fun a b => by simp [mul_smul] },
       fun g c => by
         change g • (c • v.1) = c • v.1
         rw [smul_comm g c v.1, v.2 g]⟩
    left_inv := fun f => by
      apply Subtype.ext
      refine LinearMap.ext fun c => ?_
      change c • f.1 1 = f.1 c
      rw [← map_smul, smul_eq_mul, mul_one]
    right_inv := fun v => by
      apply Subtype.ext
      change (1 : k) • v.1 = v.1
      exact one_smul k v.1
  }, fun _ => rfl⟩
