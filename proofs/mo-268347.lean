import OMAStatements.S_mo_268347

open OMA.S_mo_268347

theorem OMA.solution : type_of% @OMA.S_mo_268347.main := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hchi : Continuous chi :=
    cyclotomicCharacter.continuous 5 ℚ (AlgebraicClosure ℚ)
  have hscal : ∀ (R : Type) [CommRing R] [TopologicalSpace R] (f : G → R), Continuous f →
      Continuous (fun g => Matrix.scalar (Fin 4) (f g)) := by
    intro R _ _ f hf
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs
    · exact hf
    · exact continuous_const
  have hscal_one : ∀ (R : Type) [CommRing R] (a : R), Matrix.scalar (Fin 4) a = 1 ↔ a = 1 := by
    intro R _ a
    constructor
    · intro h
      have := congrFun (congrFun h 0) 0
      simpa [Matrix.scalar_apply] using this
    · rintro rfl; exact map_one _
  refine ⟨hchi, fun n => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, isConnected_singleton⟩
  · simp [rho, map_one]
  · intro g h
    simp [rho, map_mul, mul_pow]
  · exact hscal _ _ ((Units.continuous_val.comp hchi).pow n)
  · ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨g, rfl⟩
      simp only [normalized, rho, ← map_mul, ← mul_pow, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_pow, map_one]
    · rintro rfl
      refine ⟨1, ?_⟩
      simp [normalized, rho]
  · intro g
    simp only [rhoMod, pow_one]
    exact hscal_one _ _
  · intro g
    simp only [rhoMod, map_pow, ZMod.pow_card, pow_one]
