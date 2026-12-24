import OMAStatements.S_mo_201264
import Mathlib

open OMA.S_mo_201264 in
theorem OMA.solution : type_of% @OMA.S_mo_201264.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x u v i j k
    refine ⟨?_, ?_, ?_⟩
    · simp [liePoisson, dot3, cross3]; ring
    · simp [liePoisson, dot3, cross3, eulerMat, Matrix.det_fin_three]; ring
    · simp only [dot3, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
  · intro x v
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [liePoisson, dot3, cross3]; ring
    · rintro rfl u w
      simp [liePoisson, dot3]
    · intro hx
      by_contra h
      push Not at h
      apply hx
      have h0 := h ![0,1,0] ![0,0,1]
      have h1 := h ![0,0,1] ![1,0,0]
      have h2 := h ![1,0,0] ![0,1,0]
      simp [liePoisson, dot3, cross3] at h0 h1 h2
      funext i
      fin_cases i <;> simp [h0, h1, h2]
    · have hc : 0 ≤ casimir x := by unfold casimir; positivity
      refine ⟨Real.sqrt (casimir x), ⟨Real.sqrt_nonneg _, (Real.sq_sqrt hc).symm⟩, ?_⟩
      rintro y ⟨hy, e⟩
      rw [e, Real.sqrt_sq hy]
  · intro R x u v hR hd
    constructor
    · have key : ∀ y : Fin 3 → ℝ, casimir y = dotProduct y y := by
        intro y; simp [casimir, dotProduct, Fin.sum_univ_three]; ring
      rw [key, key, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hR, Matrix.vecMul_one]
    · have key : ∀ a b c : Fin 3 → ℝ, liePoisson a b c = Matrix.det (Matrix.of ![a,b,c]) := by
        intro a b c
        simp [liePoisson, dot3, cross3, Matrix.det_fin_three]; ring
      rw [key, key]
      have : Matrix.of ![R.mulVec x, R.mulVec u, R.mulVec v] = Matrix.of ![x,u,v] * R.transpose := by
        ext i j
        fin_cases i <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
      rw [this, Matrix.det_mul, Matrix.det_transpose, hd, mul_one]
  · intro I0 I1 I2 x t _ _ _ h0 h1 h2
    constructor
    · have := ((h0.pow 2).add (h1.pow 2)).add (h2.pow 2)
      refine (this.congr_deriv ?_).deriv
      simp; ring
    · have := ((((h0.pow 2).const_mul I0⁻¹).add ((h1.pow 2).const_mul I1⁻¹)).add ((h2.pow 2).const_mul I2⁻¹)).const_mul (1/2 : ℝ)
      refine (this.congr_deriv ?_).deriv
      simp; ring
