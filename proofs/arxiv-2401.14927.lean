import OMAStatements.S_arxiv_2401_14927

-- Problem: On the Alexander polynomial of special alternating links
-- Upstream: formal-conjectures statements/arxiv-2401.14927.lean:0 (declaration OMA.S_arxiv_2401_14927.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Polynomial
open OMA.S_arxiv_2401_14927

namespace Son71

lemma detL_nonneg {n : ℕ} (a : VertexPair n → ℕ) : 0 ≤ (reducedLaplacian a).det := by
  have hD : (Matrix.diagonal (fun e => (a e : ℝ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro e; positivity
  have := hD.mul_mul_conjTranspose_same (incidence n)
  have h2 : (reducedLaplacian a).PosSemidef := by
    unfold reducedLaplacian
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  exact h2.det_nonneg

lemma symm {n : ℕ} (a : VertexPair n → ℕ) : (reducedLaplacian a).transpose = reducedLaplacian a := by
  unfold reducedLaplacian
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

lemma poly {n : ℕ} (a : VertexPair n → ℕ) :
    graphPolynomial a = (1 + X) ^ n * C (reducedLaplacian a).det := by
  unfold graphPolynomial
  simp only []
  have h1 : ((reducedLaplacian a).map (C : ℝ →+* ℝ[X])).transpose =
      (reducedLaplacian a).map (C : ℝ →+* ℝ[X]) := by
    rw [← Matrix.transpose_map, symm]
  rw [h1]
  have h2 : (reducedLaplacian a).map (C : ℝ →+* ℝ[X]) + (X : ℝ[X]) • (reducedLaplacian a).map (C : ℝ →+* ℝ[X])
      = (1 + (X : ℝ[X])) • (reducedLaplacian a).map (C : ℝ →+* ℝ[X]) := by
    rw [add_smul, one_smul]
  rw [h2, Matrix.det_smul, Fintype.card_fin]
  congr 1
  exact ((RingHom.map_det (C : ℝ →+* ℝ[X]) (reducedLaplacian a)).symm)

end Son71

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_14927.main := by
  intro n a _
  have hd := Son71.detL_nonneg a
  have hc : ∀ k ≤ n, normalizedCoeff (graphPolynomial a) n k = (reducedLaplacian a).det := by
    intro k hk
    unfold normalizedCoeff
    rw [Son71.poly, coeff_mul_C, coeff_one_add_X_pow]
    have : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    field_simp
  refine ⟨fun k hk => ?_, fun k hk0 hk1 => ?_⟩
  · rw [Son71.poly, coeff_mul_C, coeff_one_add_X_pow]; positivity
  · rw [hc (k + 1) (by omega), hc (k - 1) (by omega), hc k (by omega)]
    nlinarith
