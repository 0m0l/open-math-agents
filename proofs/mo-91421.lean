import OMAStatements.S_mo_91421
import Mathlib

private lemma charpoly_two {F : Type} [Field F] (A : Matrix (Fin 2) (Fin 2) F) :
    A.charpoly = Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + Polynomial.C A.det := by
  rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne A 0 1 (by decide),
    Matrix.charmatrix_apply_ne A 1 0 (by decide), map_add, map_sub, map_mul, map_neg]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_91421.main := by
  refine ⟨fun F _ A ↦ charpoly_two A, ?_, ?_, ?_⟩
  · intro p k hp a_p eps hk
    refine ⟨?_, ne_comm⟩
    have hpow : (p : ZMod p) ^ (k - 1) = 0 := by
      rw [CharP.cast_eq_zero]
      exact zero_pow (by omega)
    rw [hpow, mul_zero, map_zero, add_zero]
    ring
  · intro F _ a_p eps ha
    constructor
    · intro hne heq
      apply hne
      calc a_p ^ 2 = a_p * a_p := sq a_p
        _ = a_p * (eps * a_p⁻¹) := by rw [← heq]
        _ = eps * (a_p * a_p⁻¹) := by ring
        _ = eps := by rw [mul_inv_cancel₀ ha, mul_one]
    · intro hne heq
      apply hne
      rw [← heq, sq, mul_assoc, mul_inv_cancel₀ ha, mul_one]
  · intro F _ c₁ c₂ b
    dsimp only
    let A : Matrix (Fin 2) (Fin 2) F := !![c₁, b; 0, c₂]
    have htr : A.trace = c₁ + c₂ := by rw [Matrix.trace_fin_two]; simp [A]
    have hdet : A.det = c₁ * c₂ := by rw [Matrix.det_fin_two]; simp [A]
    refine ⟨htr, hdet, ?_⟩
    rw [charpoly_two A, htr, hdet, map_add, map_mul]
    ring
