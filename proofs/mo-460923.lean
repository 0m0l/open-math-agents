import OMAStatements.S_mo_460923
import Mathlib

/-!
The statement is false. Take n = 2, A = !![0, -4; 1/4, 0] (det 1) and M = diag(4, 1/4)
(positive definite, det 1). Then A M Aᵀ = M, so M⁻¹ (A M Aᵀ) = 1 has roots 1, 1 and the
right side is 0, while A Aᵀ = diag(16, 1/16) has roots 16, 1/16 and the left side is
positive since log 16 ≠ 0.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460923.main) := by
  intro h
  have key : ∀ a b : ℝ,
      ((Matrix.diagonal ![a, b]).charpoly.roots.map (fun t => Real.log t ^ 2)).sum =
        Real.log (![a, b] 0) ^ 2 + Real.log (![a, b] 1) ^ 2 := by
    intro a b
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_two,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Multiset.map_add,
      Multiset.map_singleton, Multiset.map_singleton, Multiset.sum_add,
      Multiset.sum_singleton, Multiset.sum_singleton]
  have hAt : (!![(0 : ℝ), -4; 1 / 4, 0]).transpose = !![0, 1 / 4; -4, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hdetA : Matrix.det !![(0 : ℝ), -4; 1 / 4, 0] = 1 := by
    rw [Matrix.det_fin_two_of]
    norm_num
  have hMpd : (Matrix.diagonal ![(4 : ℝ), 1 / 4]).PosDef :=
    Matrix.PosDef.diagonal (Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩)
  have hdetM : (Matrix.diagonal ![(4 : ℝ), 1 / 4]).det = 1 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  have hu : IsUnit (Matrix.diagonal ![(4 : ℝ), 1 / 4]).det := by
    rw [hdetM]
    exact isUnit_one
  have hN : !![(0 : ℝ), -4; 1 / 4, 0] * Matrix.diagonal ![4, 1 / 4] *
      (!![(0 : ℝ), -4; 1 / 4, 0]).transpose = Matrix.diagonal ![4, 1 / 4] := by
    rw [hAt, Matrix.diagonal_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
    norm_num
  have hD : !![(0 : ℝ), -4; 1 / 4, 0] * !![(0 : ℝ), 1 / 4; -4, 0] =
      Matrix.diagonal ![16, 1 / 16] := by
    rw [Matrix.mul_fin_two, Matrix.diagonal_fin_two]
    norm_num
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hR : OMA.S_mo_460923.distance (Matrix.diagonal ![(4 : ℝ), 1 / 4])
      (!![(0 : ℝ), -4; 1 / 4, 0] * Matrix.diagonal ![4, 1 / 4] *
        (!![(0 : ℝ), -4; 1 / 4, 0]).transpose) = 0 := by
    rw [OMA.S_mo_460923.distance, hN, Matrix.nonsing_inv_mul _ hu, h1, key]
    simp
  have hL : 0 < OMA.S_mo_460923.distance 1
      (!![(0 : ℝ), -4; 1 / 4, 0] * 1 * (!![(0 : ℝ), -4; 1 / 4, 0]).transpose) := by
    rw [OMA.S_mo_460923.distance, inv_one, one_mul, mul_one, hAt, hD, key]
    apply div_pos (Real.sqrt_pos.2 ?_) two_pos
    exact add_pos_of_pos_of_nonneg
      (pow_pos (Real.log_pos (by norm_num : (1 : ℝ) < 16)) 2) (sq_nonneg _)
  have hspec := h 2 !![(0 : ℝ), -4; 1 / 4, 0] (Matrix.diagonal ![4, 1 / 4]) hdetA ⟨hMpd, hdetM⟩
  exact absurd (hspec.trans_eq hR) (not_le.2 hL)
