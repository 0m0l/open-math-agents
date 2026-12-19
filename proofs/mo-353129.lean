import OMAStatements.S_mo_353129
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_353129.main := by
  intro n X U V d hX Y A B
  have hXij : ∀ i j, X i j = ∑ k, U i k * d k * V j k := by
    intro i j
    rw [hX, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  have hYAB : Y = A * B := by
    ext i j
    show X i j ^ 2 = _
    rw [hXij]
    simp only [A, B, Matrix.mul_apply, OMA.S_mo_353129.leftFactor, OMA.S_mo_353129.rightFactor,
      Fintype.sum_prod_type]
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    ring
  refine ⟨fun l x => by rw [hYAB, Matrix.mulVec_mulVec], fun l hl x => ⟨?_, ?_⟩⟩
  · rintro ⟨hx0, hY⟩
    rw [hYAB, ← Matrix.mulVec_mulVec] at hY
    refine ⟨B *ᵥ x, fun h0 => hx0 ?_, ?_, ?_⟩
    · rw [h0, Matrix.mulVec_zero] at hY
      exact (smul_eq_zero.1 hY.symm).resolve_left hl
    · rw [← Matrix.mulVec_mulVec, hY, Matrix.mulVec_smul]
    · rw [hY, smul_smul, inv_mul_cancel₀ hl, one_smul]
  · rintro ⟨z, hz0, hz, hxz⟩
    have e : B *ᵥ (A *ᵥ z) = l • z := by rw [Matrix.mulVec_mulVec]; exact hz
    have hAz : A *ᵥ z ≠ 0 := fun h0 => hz0 (by
      rw [h0, Matrix.mulVec_zero] at e
      exact (smul_eq_zero.1 e.symm).resolve_left hl)
    refine ⟨?_, ?_⟩
    · rw [hxz]
      intro h0
      exact hAz ((smul_eq_zero.1 h0).resolve_left (inv_ne_zero hl))
    · rw [hxz, hYAB, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_smul,
        smul_smul, smul_smul, inv_mul_cancel₀ hl, mul_inv_cancel₀ hl]
