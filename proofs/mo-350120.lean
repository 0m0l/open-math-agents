import OMAStatements.S_mo_350120

-- Credit: @mjkang-estrella

open DualNumber TrivSqZeroExt

namespace OMA.P_mo_350120

universe u

variable (K : Type u) [Field K]

lemma decomp (y : DualNumber K) : y = algebraMap K _ y.fst + y.snd • ε := by
  ext
  · simp only [fst_add, algebraMap_eq_inl, fst_inl, fst_smul, fst_eps, smul_zero, add_zero]
  · simp only [snd_add, algebraMap_eq_inl, snd_inl, snd_smul, snd_eps, smul_eq_mul, mul_one, zero_add]

/-- A derivation of `K[ε]` is determined by its value on `ε`. -/
lemma ext_eps (D D' : Derivation K (DualNumber K) (DualNumber K)) (h : D ε = D' ε) : D = D' := by
  refine Derivation.ext fun y => ?_
  rw [decomp K y, map_add, map_add, D.map_algebraMap, D'.map_algebraMap, D.map_smul,
    D'.map_smul, h]

/-- The Euler derivation `a + bε ↦ bε`. -/
noncomputable def E : Derivation K (DualNumber K) (DualNumber K) :=
  Derivation.mk' ((TrivSqZeroExt.sndHom K K).smulRight ε) (by
    intro a b
    simp only [LinearMap.smulRight_apply, TrivSqZeroExt.sndHom_apply, smul_eq_mul]
    ext
    · simp only [fst_add, TrivSqZeroExt.fst_mul, fst_smul, fst_eps, smul_zero, mul_zero, add_zero]
    · simp only [TrivSqZeroExt.fst_mul, fst_smul, fst_eps, snd_eps, DualNumber.snd_mul, snd_add,
        snd_smul, smul_eq_mul, mul_zero, add_zero, mul_one, smul_zero]
      ring)

lemma E_apply (y : DualNumber K) : E K y = y.snd • ε := rfl

/-- In characteristic 2, the derivation `a + bε ↦ b`. -/
noncomputable def F (h2 : (2 : K) = 0) : Derivation K (DualNumber K) (DualNumber K) :=
  Derivation.mk' ((TrivSqZeroExt.sndHom K K).smulRight 1) (by
    intro a b
    simp only [LinearMap.smulRight_apply, TrivSqZeroExt.sndHom_apply, smul_eq_mul, mul_one]
    ext
    · simp only [fst_add, TrivSqZeroExt.fst_mul, DualNumber.snd_mul, fst_smul, fst_one,
        smul_eq_mul, mul_one]
      ring
    · simp only [snd_add, DualNumber.snd_mul, snd_smul, fst_smul, snd_one, fst_one, smul_eq_mul,
        mul_one, mul_zero, add_zero]
      linear_combination (-(a.snd * b.snd)) * h2)

lemma F_apply (h2 : (2 : K) = 0) (y : DualNumber K) : F K h2 y = y.snd • (1 : DualNumber K) := rfl

theorem odd_char (h2 : (2 : K) ≠ 0) :
    Module.finrank K (Derivation K (DualNumber K) (DualNumber K)) = 1 := by
  have hE : E K ≠ 0 := by
    intro h
    have := congrArg (fun D : Derivation K (DualNumber K) (DualNumber K) => (D ε).snd) h
    simp only [E_apply, snd_eps, snd_smul, smul_eq_mul, mul_one, Derivation.zero_apply,
      snd_zero] at this
    exact one_ne_zero this
  rw [finrank_eq_one_iff_of_nonzero' (E K) hE]
  intro D
  have hsq : D (ε * ε) = 0 := by rw [eps_mul_eps, map_zero]
  rw [D.leibniz] at hsq
  have ha : (D ε).fst = 0 := by
    have := congrArg TrivSqZeroExt.snd hsq
    simp only [smul_eq_mul, snd_add, DualNumber.snd_mul, fst_eps, snd_eps, zero_mul, zero_add,
      one_mul, snd_zero] at this
    rw [← two_mul] at this
    exact (mul_eq_zero.mp this).resolve_left h2
  refine ⟨(D ε).snd, ext_eps K _ _ ?_⟩
  rw [Derivation.smul_apply, E_apply, snd_eps, one_smul]
  ext
  · simp only [fst_smul, fst_eps, smul_zero, ha]
  · simp only [snd_smul, snd_eps, smul_eq_mul, mul_one]

theorem char_two (h2 : (2 : K) = 0) :
    Module.finrank K (Derivation K (DualNumber K) (DualNumber K)) = 2 := by
  let φ : Derivation K (DualNumber K) (DualNumber K) →ₗ[K] DualNumber K :=
    { toFun := fun D => D ε, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective φ := fun D D' h => ext_eps K D D' h
  have hsurj : Function.Surjective φ := by
    intro v
    refine ⟨v.snd • E K + v.fst • F K h2, ?_⟩
    show (v.snd • E K + v.fst • F K h2) ε = v
    rw [Derivation.add_apply, Derivation.smul_apply, Derivation.smul_apply, E_apply, F_apply]
    ext
    · simp only [fst_add, fst_smul, fst_eps, fst_one, snd_eps, smul_eq_mul, mul_zero, mul_one,
        zero_add]
    · simp only [snd_add, snd_smul, snd_eps, snd_one, fst_eps, smul_eq_mul, mul_zero, mul_one,
        add_zero]
  rw [(LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).finrank_eq]
  show Module.finrank K (K × K) = 2
  simp

end OMA.P_mo_350120

theorem OMA.solution : type_of% @OMA.S_mo_350120.main := by
  intro K _
  exact ⟨OMA.P_mo_350120.odd_char K, OMA.P_mo_350120.char_two K⟩
