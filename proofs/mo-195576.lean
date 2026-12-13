import OMAStatements.S_mo_195576

-- The determinant kills the center: a central element is a scalar `a`, with determinant
-- `a² = 1` in `𝔽₃`. So it descends to a homomorphism from `PGL₂(𝔽₃)` to the abelian group
-- `𝔽₃ˣ`, whose kernel contains every commutator, but `diag(1, -1)` has determinant `-1`.

theorem OMA.solution : type_of% @OMA.S_mo_195576.main := by
  have hsq : ∀ a : (ZMod 3)ˣ, a * a = 1 := by decide
  have hker : Subgroup.center (GL (Fin 2) (ZMod 3)) ≤
      (Matrix.GeneralLinearGroup.det : GL (Fin 2) (ZMod 3) →* (ZMod 3)ˣ).ker := by
    intro g hg
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hg
    obtain ⟨a, rfl⟩ := hg
    rw [MonoidHom.mem_ker, Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply]
    have := congrArg Units.val (hsq a)
    simp only [Units.val_mul, Units.val_one] at this
    simp
    clear this
    revert a
    decide
  let ψ := QuotientGroup.lift (Subgroup.center (GL (Fin 2) (ZMod 3)))
    (Matrix.GeneralLinearGroup.det : GL (Fin 2) (ZMod 3) →* (ZMod 3)ˣ) hker
  let D : GL (Fin 2) (ZMod 3) := ⟨!![1, 0; 0, -1], !![1, 0; 0, -1], by decide, by decide⟩
  intro htop
  have hmem : (QuotientGroup.mk D : GL (Fin 2) (ZMod 3) ⧸ Subgroup.center _) ∈
      commutator (GL (Fin 2) (ZMod 3) ⧸ Subgroup.center (GL (Fin 2) (ZMod 3))) := by
    rw [htop]; trivial
  have h1 := Abelianization.commutator_subset_ker ψ hmem
  rw [MonoidHom.mem_ker] at h1
  have h2 : ψ (QuotientGroup.mk D) = Matrix.GeneralLinearGroup.det D := rfl
  rw [h2, Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply] at h1
  revert h1
  decide
