import OMAReductions.R_mo_95337_R1

-- Credit: @bigdegenenergy

open CategoryTheory BigOperators OMA.S_mo_95337

private theorem linearCharacter_of_comm {G : Type} [Group G] [Finite G]
    (hc : ∀ a b : G, a * b = b * a) (V : FDRep ℂ G) [Simple V] :
    ∃ θ : G →* ℂˣ, ∀ g : G, (θ g : ℂ) = V.character g := by
  classical
  letI := Fintype.ofFinite G
  -- In a commutative group, every action operator is equivariant.
  let a : G →* End V :=
    { toFun := fun g => ⟨Action.ρ V g, fun k => by
        rw [← End.mul_def, ← End.mul_def, ← map_mul, ← map_mul, hc g k]⟩
      map_one' := by
        apply Action.hom_ext
        exact map_one (Action.ρ V)
      map_mul' := fun g k => by
        apply Action.hom_ext
        exact map_mul (Action.ρ V) g k }
  -- Schur's lemma makes these operators scalars.
  have hd : Module.finrank ℂ (End V) = 1 :=
    CategoryTheory.finrank_endomorphism_simple_eq_one ℂ V
  let e : ℂ ≃ₐ[ℂ] End V := AlgEquiv.ofBijective (Algebra.ofId ℂ (End V))
    (Module.Free.bijective_algebraMap_of_finrank_eq_one hd)
  let coeff : G →* ℂ := e.symm.toMonoidHom.comp a
  have hscalar (g : G) : V.ρ g = coeff g • (1 : V →ₗ[ℂ] V) := by
    have h : algebraMap ℂ (End V) (coeff g) = a g := e.apply_symm_apply (a g)
    rw [Algebra.algebraMap_eq_smul_one] at h
    exact (congrArg (fun f : End V => (show V ⟶ V from f).hom.hom.hom) h).symm
  have hchar (g : G) : V.character g = coeff g * (Module.finrank ℂ V : ℂ) := by
    rw [FDRep.character, hscalar, map_smul, LinearMap.trace_one, smul_eq_mul]
  -- As the character has norm one, the dimension must be one.
  have hnorm := (FDRep.simple_iff_char_is_norm_one V).mp (inferInstance : Simple V)
  have hprod (g : G) : V.character g * V.character g⁻¹ = (Module.finrank ℂ V : ℂ)^2 := by
    have hm : coeff g * coeff g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [hchar, hchar]
    calc
      _ = (coeff g * coeff g⁻¹) * (Module.finrank ℂ V : ℂ)^2 := by ring
      _ = _ := by rw [hm, one_mul]
  simp_rw [hprod, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at hnorm
  have hcard : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hsq : (Module.finrank ℂ V : ℂ)^2 = 1 :=
    mul_left_cancel₀ hcard (hnorm.trans (mul_one _).symm)
  have hdim : Module.finrank ℂ V = 1 := by
    have hh : (Module.finrank ℂ V)^2 = 1 := by exact_mod_cast hsq
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) (hh.trans (one_pow 2).symm)
  refine ⟨coeff.toHomUnits, fun g => ?_⟩
  rw [MonoidHom.coe_toHomUnits, hchar, hdim, Nat.cast_one, mul_one]

private theorem isMGroup_of_comm (G : Type) [Group G] [Finite G]
    (hc : ∀ a b : G, a * b = b * a) : IsMGroup G := by
  classical
  letI := Fintype.ofFinite G
  intro V hV
  letI := hV
  obtain ⟨θ, hθ⟩ := linearCharacter_of_comm hc V
  refine ⟨⊤, θ.comp (⊤ : Subgroup G).subtype, fun g => ?_⟩
  have hcard : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hconj (x : G) : x * g * x⁻¹ = g := by rw [hc x g, mul_assoc, mul_inv_cancel, mul_one]
  rw [inducedClassFun, Subgroup.card_top, finsum_eq_sum_of_fintype]
  simp only [Subgroup.mem_top, dif_pos, MonoidHom.comp_apply, Subgroup.subtype_apply, hconj, hθ,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

theorem OMA.solution : OMA.R_mo_95337_R1.H1 := by
  intro G _ _ H hc V _ θ hθ
  exact ⟨H, isMGroup_of_comm H hc, θ, hθ⟩
