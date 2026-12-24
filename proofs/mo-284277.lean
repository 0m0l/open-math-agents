import OMAStatements.S_mo_284277

open OMA.S_mo_284277

theorem OMA.solution : type_of% @OMA.S_mo_284277.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n r u v
    constructor
    · intro i
      rw [norm_smul, Circle.norm_coe, one_mul, v.2.1 i]
    · intro i j hij
      rw [inner_smul_left, inner_smul_right, v.2.2 hij, mul_zero, mul_zero]
  · intro n r hr u v h
    let i : Fin r := ⟨0, hr⟩
    apply Subtype.ext
    change (u : ℂ) = 1
    apply v.2.linearIndependent.smul_left_injective i
    simpa using congrFun h i
  · intro n
    let e : ComplexStiefel n 1 ≃ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
      { toFun := fun v => ⟨v.1 0, by
          rw [Metric.mem_sphere, dist_zero_right, v.2.1 0]⟩
        invFun := fun x => ⟨fun _ => x.1, by
          refine ⟨fun _ => ?_, fun i j h => (h (Subsingleton.elim i j)).elim⟩
          simpa only [Metric.mem_sphere, dist_zero_right] using x.2⟩
        left_inv := by
          intro v
          apply Subtype.ext
          funext i
          exact congrArg v.1 (Subsingleton.elim 0 i)
        right_inv := fun _ => rfl }
    exact ⟨e, fun _ _ => rfl⟩
