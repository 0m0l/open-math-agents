import OMAStatements.S_mo_300929

-- Previous proof credited @Interne52105110 (#195255); shortened by @cgaray using Claude Code.

theorem OMA.solution : type_of% @OMA.S_mo_300929.main := by
  intro A m₂ m₃
  have two_zero_mod_two : (2 : ZMod 2) = 0 := by decide
  have two_ne_zero_mod_three : (2 : ZMod 3) ≠ 0 := by decide
  have maps (K : Type) [Field K] : Subsingleton (A →+* K) ∧
      (Nonempty (A →+* K) ↔ (2 : K) ≠ 0) := by
    constructor
    · exact ⟨fun f g => IsLocalization.ringHom_ext (Submonoid.powers (2 : ℤ))
        (Subsingleton.elim _ _)⟩
    · constructor
      · rintro ⟨f⟩
        have h := (IsLocalization.Away.algebraMap_isUnit (S := A) (2 : ℤ)).map f
        simpa only [map_ofNat] using h.ne_zero
      · intro h
        exact ⟨Localization.awayLift (Int.castRingHom K) (2 : ℤ) (by simpa using h.isUnit)⟩
  have e₂ : (ℤ ⧸ m₂) ≃+* ZMod 2 :=
    RingHom.quotientKerEquivOfSurjective (f := Int.castRingHom (ZMod 2)) ZMod.intCast_surjective
  have e₃ : (ℤ ⧸ m₃) ≃+* ZMod 3 :=
    RingHom.quotientKerEquivOfSurjective (f := Int.castRingHom (ZMod 3)) ZMod.intCast_surjective
  refine ⟨inferInstance, RingHom.ker_isMaximal_of_surjective _ ZMod.intCast_surjective,
    RingHom.ker_isMaximal_of_surjective _ ZMod.intCast_surjective, ?_, maps,
    (maps ℂ).2.mpr (by norm_num), ?_, ?_⟩
  · intro h
    have mem₂ : (2 : ℤ) ∈ m₂ := RingHom.mem_ker.mpr (by simpa using two_zero_mod_two)
    have mem₃ : (2 : ℤ) ∈ m₃ := h ▸ mem₂
    exact two_ne_zero_mod_three (by simpa using RingHom.mem_ker.mp mem₃)
  · exact ⟨fun f ↦ (maps (ZMod 2)).2.mp ⟨e₂.toRingHom.comp f⟩ two_zero_mod_two⟩
  · obtain ⟨f⟩ := (maps (ZMod 3)).2.mpr two_ne_zero_mod_three
    exact ⟨e₃.symm.toRingHom.comp f⟩
