import OMAStatements.S_mo_264738
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_264738.main := by
  constructor
  · intro n A b c x hx
    constructor
    · constructor
      · intro h
        funext i
        have hi := congr_fun h i
        simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec_diagonal] at hi ⊢
        have hmul : x i * (A.mulVec x i + b i + c i * (x i)⁻¹) = 0 := by rw [hi, mul_zero]
        have hxi := hx i
        have hcancel : x i * (c i * (x i)⁻¹) = c i := by field_simp
        linarith
      · intro h
        funext i
        have hi := congr_fun h i
        simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec_diagonal] at hi ⊢
        have hxi := hx i
        apply mul_left_cancel₀ hxi
        rw [mul_zero]
        have hcancel : x i * (c i * (x i)⁻¹) = c i := by field_simp
        linarith
    · suffices hEq :
          ((Matrix.diagonal x).transpose * A * Matrix.diagonal x +
            (Matrix.diagonal x).transpose * Matrix.diagonal b + Matrix.diagonal c).mulVec (fun _ => 1) =
          (fun i => x i * A.mulVec x i) + (Matrix.diagonal b).mulVec x + c by
        rw [hEq]
      funext i
      have hdx : (Matrix.diagonal x).mulVec (fun _ => 1) = x := by
        funext j; simp [Matrix.mulVec_diagonal]
      simp only [Matrix.add_mulVec, Pi.add_apply, Matrix.diagonal_transpose,
        Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hdx, Matrix.mulVec_diagonal, mul_one]
      ring
  · intro n a b c ha hc hdisc
    let x : Fin n → ℝ := fun i => (-b i + Real.sqrt (b i ^ 2 - 4 * a i * c i)) / (2 * a i)
    have hquad : ∀ i, a i * x i ^ 2 + b i * x i + c i = 0 := by
      intro i
      have hai : a i ≠ 0 := ne_of_gt (ha i)
      have hsq : Real.sqrt (b i ^ 2 - 4 * a i * c i) ^ 2 = b i ^ 2 - 4 * a i * c i :=
        Real.sq_sqrt (by linarith [hdisc i])
      simp only [x]
      field_simp [hai]
      ring_nf at hsq ⊢
      linarith
    have hx : ∀ i, x i ≠ 0 := by
      intro i hxi
      have h0 := hquad i
      rw [hxi] at h0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero, zero_add] at h0
      exact hc i h0
    refine ⟨x, hx, ?_⟩
    funext i
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec_diagonal]
    have hxi := hx i
    apply mul_left_cancel₀ hxi
    rw [mul_zero]
    have hcancel : x i * (c i * (x i)⁻¹) = c i := by field_simp
    have hq := hquad i
    nlinarith
