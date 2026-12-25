import OMAStatements.S_mo_201264

open OMA.S_mo_201264

theorem OMA.solution : type_of% @OMA.S_mo_201264.main := by
  have key : ∀ a b c : Fin 3 → ℝ, liePoisson a b c = Matrix.det (eulerMat a b c) := fun a b c => by
    simp [liePoisson, dot3, cross3, eulerMat, Matrix.det_fin_three]; ring
  refine ⟨fun x u v i j k => ⟨by simp [liePoisson, dot3, cross3]; ring, key .., by
      intro e; simp [dot3, cross3]; ring⟩,
    fun x v => ⟨by simp [liePoisson, dot3, cross3]; ring, fun h u w => by simp [h, liePoisson, dot3],
      fun hx => ?_, √(casimir x), ⟨Real.sqrt_nonneg _,
        (Real.sq_sqrt (by unfold casimir; positivity)).symm⟩,
      fun y ⟨hy, e⟩ => by rw [e, Real.sqrt_sq hy]⟩,
    fun R x u v hR hd => ⟨?_, ?_⟩,
    fun I0 I1 I2 x t _ _ _ h0 h1 h2 =>
      ⟨((((h0.pow 2).add (h1.pow 2)).add (h2.pow 2)).congr_deriv (by simp; ring)).deriv,
       (((((h0.pow 2).const_mul I0⁻¹).add ((h1.pow 2).const_mul I1⁻¹)).add
        ((h2.pow 2).const_mul I2⁻¹)).const_mul (1/2 : ℝ) |>.congr_deriv (by simp; ring)).deriv⟩⟩
  · contrapose! hx
    have h0 := hx ![0,1,0] ![0,0,1]
    have h1 := hx ![0,0,1] ![1,0,0]
    have h2 := hx ![1,0,0] ![0,1,0]
    funext i
    fin_cases i <;> simp_all [liePoisson, dot3, cross3]
  · have key : ∀ y : Fin 3 → ℝ, casimir y = dotProduct y y := fun y => by
      simp [casimir, dotProduct, Fin.sum_univ_three]; ring
    rw [key, key, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hR, Matrix.vecMul_one]
  · have : eulerMat (R.mulVec x) (R.mulVec u) (R.mulVec v) = eulerMat x u v * R.transpose := by
      ext i j
      fin_cases i <;> simp [eulerMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
    rw [key, key, this, Matrix.det_mul, Matrix.det_transpose, hd, mul_one]
