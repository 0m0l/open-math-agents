import OMAStatements.S_arxiv_2401_14927
import Mathlib

namespace OMA.P2401

open Polynomial OMA.S_arxiv_2401_14927

theorem symmL {n : ℕ} (a : VertexPair n → ℕ) : (reducedLaplacian a).transpose = reducedLaplacian a := by
  simp only [reducedLaplacian, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.transpose_transpose, Matrix.mul_assoc]

theorem psdL {n : ℕ} (a : VertexPair n → ℕ) : (reducedLaplacian a).PosSemidef := by
  have hD : (Matrix.diagonal (fun e => (a e : ℝ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun e => by positivity)
  have := hD.mul_mul_conjTranspose_same (incidence n)
  simpa [reducedLaplacian, Matrix.conjTranspose_eq_transpose_of_trivial] using this

theorem gp_eq {n : ℕ} (a : VertexPair n → ℕ) :
    graphPolynomial a = C (reducedLaplacian a).det * (X + 1) ^ n := by
  unfold graphPolynomial
  simp only
  have ht : ((reducedLaplacian a).map (C : ℝ →+* ℝ[X])).transpose =
      (reducedLaplacian a).map (C : ℝ →+* ℝ[X]) := by
    rw [← Matrix.transpose_map, symmL]
  rw [ht]
  have h2 : (reducedLaplacian a).map (C : ℝ →+* ℝ[X]) + (X : ℝ[X]) •
      (reducedLaplacian a).map (C : ℝ →+* ℝ[X]) =
      (X + 1 : ℝ[X]) • (reducedLaplacian a).map (C : ℝ →+* ℝ[X]) := by
    rw [add_smul, one_smul, add_comm]
  rw [h2, Matrix.det_smul, Fintype.card_fin,
    show ((reducedLaplacian a).map (C : ℝ →+* ℝ[X])).det = C (reducedLaplacian a).det from
      (RingHom.map_det C _).symm]
  ring

theorem coeff_gp {n : ℕ} (a : VertexPair n → ℕ) (k : ℕ) :
    (graphPolynomial a).coeff k = (reducedLaplacian a).det * (n.choose k : ℝ) := by
  rw [gp_eq, coeff_C_mul, coeff_X_add_one_pow]

theorem norm_gp {n : ℕ} (a : VertexPair n → ℕ) (k : ℕ) (hk : k ≤ n) :
    normalizedCoeff (graphPolynomial a) n k = (reducedLaplacian a).det := by
  unfold normalizedCoeff
  rw [coeff_gp]
  have : (n.choose k : ℝ) ≠ 0 := by
    have := Nat.choose_pos hk
    positivity
  field_simp

theorem main' (n : ℕ) (a : VertexPair n → ℕ) :
    (∀ k ≤ n, 0 ≤ (graphPolynomial a).coeff k) ∧
      ∀ k, 0 < k → k < n →
        normalizedCoeff (graphPolynomial a) n (k + 1) *
          normalizedCoeff (graphPolynomial a) n (k - 1) ≤
          normalizedCoeff (graphPolynomial a) n k ^ 2 := by
  refine ⟨fun k _ => ?_, fun k hk0 hkn => ?_⟩
  · rw [coeff_gp]
    exact mul_nonneg (psdL a).det_nonneg (by positivity)
  · rw [norm_gp a (k + 1) (by omega), norm_gp a (k - 1) (by omega), norm_gp a k (by omega)]
    nlinarith

end OMA.P2401

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_14927.main :=
  fun n a _ => OMA.P2401.main' n a
