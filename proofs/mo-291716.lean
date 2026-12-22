import OMAStatements.S_mo_291716

theorem OMA.solution : type_of% @OMA.S_mo_291716.main := by
  intro R M _ _ _ _ _
  refine ⟨fun m₁ m₂ => TrivSqZeroExt.inr_mul_inr R m₁ m₂, ?_, ?_⟩
  · intro x y
    refine ⟨rfl, ?_⟩
    change x.fst • y.snd + MulOpposite.op y.fst • x.snd = x.fst • y.snd + y.fst • x.snd
    rw [op_smul_eq_smul]
  · intro μ hl hr hsq r₁ r₂ m₁ m₂
    have h1 : (r₁, m₁) = r₁ • ((1 : R), (0 : M)) + (0, m₁) := by
      ext <;> simp
    have h2 : (r₂, m₂) = r₂ • ((1 : R), (0 : M)) + (0, m₂) := by
      ext <;> simp
    rw [h1, h2]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hl, hr, hsq]
    ext
    · simp [smul_eq_mul, mul_comm]
    · simp [add_comm]
