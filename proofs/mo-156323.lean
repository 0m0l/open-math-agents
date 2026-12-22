import OMAStatements.S_mo_156323

open Matrix OMA.S_mo_156323

theorem OMA.solution : type_of% @OMA.S_mo_156323.main := by
  intro n r D B C A hA x hx
  let z : ℂ := (1 - x)⁻¹
  let S : Matrix (Fin r) (Fin r) ℂ := ∑ j ∈ Finset.range r, (z • A) ^ j
  let K : Matrix (Fin r) (Fin r) ℂ := Matrix.scalar _ (x - 1) + A
  have hz : (x - 1) * z = -1 := by
    dsimp [z]
    have hn : (1 : ℂ) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    rw [show x - 1 = -(1 - x) by ring, neg_mul, mul_inv_cancel₀ hn]
  have hK : K = (x - 1) • (1 - z • A) := by
    rw [smul_sub, smul_smul, hz, neg_one_smul, sub_neg_eq_add]
    rw [Matrix.smul_one_eq_diagonal]
    rfl
  have hp : (z • A)^r = 0 := by rw [smul_pow, hA, smul_zero]
  have hKS : K * -(z • S) = 1 := by
    rw [hK, mul_neg, smul_mul_assoc, mul_smul_comm, smul_smul, hz, neg_one_smul, neg_neg]
    dsimp [S]
    rw [mul_neg_geom_sum, hp, sub_zero]
  have hinv : K⁻¹ = -(z • S) := Matrix.inv_eq_right_inv hKS
  have hnil : IsNilpotent (-A) := ⟨r, by rw [neg_pow, hA, mul_zero]⟩
  have hchar : (-A).charpoly = Polynomial.X ^ r := by
    have hh := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil
    rw [Fintype.card_fin] at hh
    exact sub_eq_zero.mp hh.eq_zero
  have hdet : K.det = (x - 1)^r := by
    have he := Matrix.eval_charpoly (-A) (x - 1)
    rw [hchar, Polynomial.eval_pow, Polynomial.eval_X, sub_neg_eq_add] at he
    exact he.symm
  let : Invertible K := Matrix.invertibleOfIsUnitDet K (by rw [hdet]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero r (sub_ne_zero.mpr hx)))
  have hb : Matrix.scalar _ x - splitMatrix D B C A =
      Matrix.fromBlocks (Matrix.scalar _ x - D) (-B) C K := by
    ext i j
    cases i <;> cases j <;> simp [splitMatrix, K, Matrix.scalar_apply, Matrix.diagonal_apply]
    split <;> simp_all [Matrix.one_apply]
    ring
  rw [Matrix.eval_charpoly, hb, Matrix.det_fromBlocks₂₂, hdet, Matrix.invOf_eq_nonsing_inv, hinv,
    Matrix.eval_charpoly]
  unfold pathMatrix
  change _ = _ * (Matrix.scalar _ x - (D + B * (z • S) * C)).det
  rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, sub_add_eq_sub_sub]
