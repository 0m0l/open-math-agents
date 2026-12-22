import OMAStatements.S_mo_287826
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_287826.main := by
  intro n a b θ C hC x
  have key : ∀ c : ℝ, θ ⬝ᵥ C⁻¹.mulVec (a - c • b)
      = θ ⬝ᵥ C⁻¹.mulVec a - c * (θ ⬝ᵥ C⁻¹.mulVec b) := by
    intro c
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  constructor
  · intro h
    have hx : C.mulVec x = a - Real.exp (θ ⬝ᵥ x) • b := by
      have := sub_eq_zero.mp h
      exact this.symm
    have hx2 : x = C⁻¹.mulVec (a - Real.exp (θ ⬝ᵥ x) • b) := by
      rw [← hx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul C hC, Matrix.one_mulVec]
    have hs : θ ⬝ᵥ x = θ ⬝ᵥ C⁻¹.mulVec a - Real.exp (θ ⬝ᵥ x) * (θ ⬝ᵥ C⁻¹.mulVec b) := by
      conv_lhs => rw [hx2]
      rw [key]
    refine ⟨(θ ⬝ᵥ C⁻¹.mulVec b) * Real.exp (θ ⬝ᵥ x), ?_, ?_⟩
    · have e : θ ⬝ᵥ C⁻¹.mulVec a
          = θ ⬝ᵥ x + (θ ⬝ᵥ C⁻¹.mulVec b) * Real.exp (θ ⬝ᵥ x) := by linarith
      rw [e, Real.exp_add]
      ring
    · have e : θ ⬝ᵥ C⁻¹.mulVec a - (θ ⬝ᵥ C⁻¹.mulVec b) * Real.exp (θ ⬝ᵥ x) = θ ⬝ᵥ x := by
        linarith
      rw [e]
      exact hx2
  · rintro ⟨w, hw, hx⟩
    have hβ : Real.exp (θ ⬝ᵥ C⁻¹.mulVec a - w) * (θ ⬝ᵥ C⁻¹.mulVec b) = w := by
      rw [Real.exp_sub, div_mul_eq_mul_div, mul_comm, ← hw, mul_div_assoc,
        div_self (Real.exp_pos w).ne', mul_one]
    have hs : θ ⬝ᵥ x = θ ⬝ᵥ C⁻¹.mulVec a - w := by
      rw [hx, key, hβ]
    have hCx : C.mulVec x = a - Real.exp (θ ⬝ᵥ C⁻¹.mulVec a - w) • b := by
      rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C hC, Matrix.one_mulVec]
    rw [hs, hCx, sub_self]
