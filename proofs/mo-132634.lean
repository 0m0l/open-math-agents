import OMAStatements.S_mo_132634
import Mathlib

namespace OMA_H_S
open OMA.S_mo_132634 Matrix

lemma key (R : Type) [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A.transpose * J2 R * A = A.det • J2 R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_132634.main := by
  refine ⟨?_, ?_, OMA_H_S.key, ?_⟩
  · intro G _ H Γ K V f hΓ hK
    refine ⟨?_, ?_, ?_⟩
    · intro γ hγ h
      exact hΓ _ hγ _
    · intro k hk h
      exact hK _ hk _
    · rintro h₁ h₂ ⟨γ, hγ, k, hk, rfl⟩
      exact ⟨γ, hγ, k, hk, rfl⟩
  · rintro G _ H Γ h₁ h₂ ⟨γ, hγ, e⟩
    have hm : γ ∈ H := by
      have : γ = (h₂ : G) * (h₁ : G)⁻¹ := by rw [e]; group
      rw [this]; exact H.mul_mem h₂.2 (H.inv_mem h₁.2)
    exact ⟨⟨γ, hm⟩, hγ, Subtype.ext e⟩
  · intro R _ A B J M
    have hJt : (OMA.S_mo_132634.J2 R).transpose = -OMA.S_mo_132634.J2 R := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_132634.J2]
    have hJJ : OMA.S_mo_132634.J2 R * OMA.S_mo_132634.J2 R = -1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_132634.J2, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨?_, ?_, ?_⟩
    · simp only [J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, hJt, Matrix.transpose_zero, neg_zero]
    · simp only [J, Matrix.fromBlocks_multiply, hJJ, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg, neg_zero]
    · have e : M.transpose * J * M = Matrix.fromBlocks (A.det • OMA.S_mo_132634.J2 R) 0 0 (B.det • OMA.S_mo_132634.J2 R) := by
        simp only [M, J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.transpose_zero, OMA_H_S.key]
      rw [e]
      simp only [J, Matrix.fromBlocks_inj, true_and]
      have aux : ∀ d : R, d • OMA.S_mo_132634.J2 R = OMA.S_mo_132634.J2 R ↔ d = 1 := by
        intro d
        constructor
        · intro h
          have := congrFun (congrFun h 0) 1
          simpa [OMA.S_mo_132634.J2] using this
        · rintro rfl; exact one_smul _ _
      rw [aux, aux]
