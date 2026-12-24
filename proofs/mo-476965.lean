import OMAStatements.S_mo_476965
import Mathlib

namespace OMA_H_S
open Matrix

lemma key (R : Type) [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (T : R) :
    Matrix.det (1 - T • A) = 1 - A.trace * T + A.det * T ^ 2 := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_476965.main := by
  refine ⟨OMA_H_S.key, ?_, ?_, ?_⟩
  · intro K _ A B h
    rw [OMA_H_S.key, OMA_H_S.key] at h
    have ht : ∀ M : Matrix (Fin 2) (Fin 2) K, (M.map Polynomial.C).trace = Polynomial.C M.trace := by
      intro M; simp [Matrix.trace_fin_two]
    have hd : ∀ M : Matrix (Fin 2) (Fin 2) K, (M.map Polynomial.C).det = Polynomial.C M.det := by
      intro M; simp [Matrix.det_fin_two]
    rw [ht, ht, hd, hd] at h
    have h1 := congrArg (fun p => Polynomial.coeff p 1) h
    have h2 := congrArg (fun p => Polynomial.coeff p 2) h
    simp [Polynomial.coeff_one, Polynomial.coeff_X_pow] at h1 h2
    exact ⟨h1, h2⟩
  · intro R _ m n A B T
    have : (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R) - T • Matrix.fromBlocks A 0 0 B
        = Matrix.fromBlocks (1 - T • A) 0 0 (1 - T • B) := by
      rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, sub_eq_add_neg, Matrix.fromBlocks_neg,
        Matrix.fromBlocks_add]
      simp [sub_eq_add_neg]
    rw [this, Matrix.det_fromBlocks_zero₂₁]
  · intro K _ S a b q T hT h p hp hS
    have := h p hp hS
    have h' : a p * T = b p * T := by linear_combination -this
    exact mul_right_cancel₀ hT h'
