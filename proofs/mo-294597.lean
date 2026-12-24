import OMAStatements.S_mo_294597

open scoped CStarAlgebra ComplexOrder Matrix
open OMA.S_mo_294597 (PreservesOrthogonality)

theorem OMA.solution : type_of% @OMA.S_mo_294597.main := by
  constructor
  · intro A B _ _ _ _ _ _ φ
    constructor
    · intro m n X Y
      simp only [Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero φ)]
    · intro hφ a b ha hb hab
      let x := CFC.sqrt (φ a)
      let y := CFC.sqrt (φ b)
      have hx : star x = x := (CFC.sqrt_nonneg (φ a)).isSelfAdjoint.star_eq
      have hy : star y = y := (CFC.sqrt_nonneg (φ b)).isSelfAdjoint.star_eq
      have hxx : x * x = φ a := CFC.sqrt_mul_sqrt_self _ (map_nonneg φ ha)
      have hyy : y * y = φ b := CFC.sqrt_mul_sqrt_self _ (map_nonneg φ hb)
      have hab' := hφ a b ha hb hab
      -- Orthogonality passes to the square roots by the C⋆-identity.
      have hxb : x * φ b = 0 := by
        apply (CStarRing.star_mul_self_eq_zero_iff _).mp
        rw [star_mul, hx, ← mul_assoc (star (φ b) * x), mul_assoc (star (φ b)) x x,
          hxx, mul_assoc, hab', mul_zero]
      have hxy : x * y = 0 := by
        apply (CStarRing.mul_star_self_eq_zero_iff _).mp
        rw [star_mul, hx, hy, ← mul_assoc, mul_assoc x y y, hyy, hxb, zero_mul]
      have hyx : y * x = 0 := by
        simpa only [star_mul, hx, hy, star_zero] using congrArg star hxy
      refine ⟨!![x, y], ?_, ?_⟩
      · ext i j
        fin_cases i
        fin_cases j
        simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hy, hxx, hyy, map_add]
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, hx, hy, hxx, hyy, hxy, hyx]
  · let average : (ℂ × ℂ) →CP ℂ :=
      { toLinearMap := (1 / 2 : ℝ) • (LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ)
        map_cstarMatrix_nonneg' := by
          intro k M hM
          let fst : (ℂ × ℂ) →CP ℂ := NonUnitalStarAlgHom.fst ℂ ℂ ℂ
          let snd : (ℂ × ℂ) →CP ℂ := NonUnitalStarAlgHom.snd ℂ ℂ ℂ
          change 0 ≤ (1 / 2 : ℝ) • (M.map fst + M.map snd)
          exact smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (add_nonneg (fst.map_cstarMatrix_nonneg M hM) (snd.map_cstarMatrix_nonneg M hM)) }
    refine ⟨average, ?_, ?_⟩
    · intro z
      change ‖(1 / 2 : ℝ) • (z.1 + z.2)‖ ≤ max ‖z.1‖ ‖z.2‖
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h₁ := le_max_left ‖z.1‖ ‖z.2‖
      have h₂ := le_max_right ‖z.1‖ ‖z.2‖
      linarith [norm_add_le z.1 z.2]
    · intro h
      have h₁ : (0 : ℂ × ℂ) ≤ (1, 0) := ⟨zero_le_one, le_rfl⟩
      have h₂ : (0 : ℂ × ℂ) ≤ (0, 1) := ⟨le_rfl, zero_le_one⟩
      have h₀ : (1, 0) * (0, 1) = (0 : ℂ × ℂ) := by simp
      have hprod := h (1, 0) (0, 1) h₁ h₂ h₀
      change ((1 / 2 : ℝ) • ((1 : ℂ) + 0)) * ((1 / 2 : ℝ) • ((0 : ℂ) + 1)) = 0 at hprod
      norm_num [Complex.real_smul] at hprod
