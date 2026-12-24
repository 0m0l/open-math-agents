import OMAStatements.S_mo_477985

theorem OMA.solution : type_of% @OMA.S_mo_477985.main := by
  intro A B C M _ _ _ _ _ _ _ _ _ _ _ f
  let : Module C M := Module.compHom M f.toRingHom
  let : Module Cᵐᵒᵖ M := Module.compHom M f.toRingHom.op
  let : IsCentralScalar C M := ⟨fun c m => op_smul_eq_smul (f c) m⟩
  let : IsScalarTower A C M :=
    ⟨fun a c m => (map_smul f a c ▸ smul_assoc a (f c) m : f (a • c) • m = a • (f c • m))⟩
  refine ⟨{
    toFun := fun ⟨φ, hφ⟩ =>
      ⟨{
        toFun := fun c => TrivSqZeroExt.inl c + TrivSqZeroExt.inr (TrivSqZeroExt.snd (φ c))
        map_one' := by
          have h1 : TrivSqZeroExt.snd (φ 1) = 0 := by
            rw [map_one]
            rfl
          rw [h1, TrivSqZeroExt.inr_zero, add_zero, TrivSqZeroExt.inl_one]
        map_mul' := fun x y => by
          have hfx : TrivSqZeroExt.fst (φ x) = f x := AlgHom.congr_fun hφ x
          have hfy : TrivSqZeroExt.fst (φ y) = f y := AlgHom.congr_fun hφ y
          apply TrivSqZeroExt.ext
          · simp
          · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
              zero_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
              TrivSqZeroExt.fst_inr, add_zero]
            have hm := congrArg TrivSqZeroExt.snd (map_mul φ x y)
            rw [TrivSqZeroExt.snd_mul, hfx, hfy] at hm
            exact hm
        map_zero' := by
          have h0 : TrivSqZeroExt.snd (φ 0) = 0 := by
            rw [map_zero]
            rfl
          rw [h0, TrivSqZeroExt.inr_zero, add_zero, TrivSqZeroExt.inl_zero]
        map_add' := fun x y => by
          apply TrivSqZeroExt.ext
          · simp
          · simp [map_add]
        commutes' := fun a => by
          apply TrivSqZeroExt.ext
          · simp; rfl
          · simp; rfl
      }, by
        ext c
        simp⟩
    invFun := fun ⟨ψ, hψ⟩ =>
      ⟨{
        toFun := fun c => TrivSqZeroExt.inl (f c) + TrivSqZeroExt.inr (TrivSqZeroExt.snd (ψ c))
        map_one' := by
          have h1 : TrivSqZeroExt.snd (ψ 1) = 0 := by
            rw [map_one]
            rfl
          rw [h1, TrivSqZeroExt.inr_zero, add_zero, map_one, TrivSqZeroExt.inl_one]
        map_mul' := fun x y => by
          have hcx : TrivSqZeroExt.fst (ψ x) = x := AlgHom.congr_fun hψ x
          have hcy : TrivSqZeroExt.fst (ψ y) = y := AlgHom.congr_fun hψ y
          apply TrivSqZeroExt.ext
          · simp [map_mul]
          · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
              zero_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
              TrivSqZeroExt.fst_inr, add_zero]
            have hm := congrArg TrivSqZeroExt.snd (map_mul ψ x y)
            rw [TrivSqZeroExt.snd_mul, hcx, hcy] at hm
            exact hm
        map_zero' := by
          have h0 : TrivSqZeroExt.snd (ψ 0) = 0 := by
            rw [map_zero]
            rfl
          rw [h0, TrivSqZeroExt.inr_zero, add_zero, map_zero, TrivSqZeroExt.inl_zero]
        map_add' := fun x y => by
          apply TrivSqZeroExt.ext
          · simp [map_add]
          · simp [map_add]
        commutes' := fun a => by
          apply TrivSqZeroExt.ext
          · simp [f.commutes]; rfl
          · simp; rfl
      }, by
        ext c
        simp⟩
    left_inv := fun ⟨φ, hφ⟩ => by
      apply Subtype.ext
      ext c
      · simp
        exact (AlgHom.congr_fun hφ c).symm
      · simp
    right_inv := fun ⟨ψ, hψ⟩ => by
      apply Subtype.ext
      ext c
      · simp
        exact (AlgHom.congr_fun hψ c).symm
      · simp
  }⟩
