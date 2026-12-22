import OMAStatements.S_mo_159235

open OMA.S_mo_159235
open Polynomial Matrix

theorem OMA.solution : type_of% @OMA.S_mo_159235.main := by
  classical
  intro V _ _ hn A p q e k d hp hq hpq hrows hd P hEq
  have hp0 : p ≠ 0 := by linarith
  have hpos : 0 < p⁻¹ := inv_pos.mpr (by linarith)
  have hval : 1 + p * p⁻¹ ^ 2 - p⁻¹ * (p + 1) = 0 := by
    field_simp
    <;> ring
  let M : Matrix V V ℚ[X] :=
    (1 + C p * X ^ 2) • (1 : Matrix V V ℚ[X]) - (X : ℚ[X]) • A.map C
  let N : Matrix V V ℚ :=
    (1 + p * p⁻¹ ^ 2) • (1 : Matrix V V ℚ) - p⁻¹ • A
  have hmap : (evalRingHom p⁻¹).mapMatrix M = N := by
    ext i j
    by_cases hij : i = j
    · simp [M, N, Matrix.one_apply, hij, smul_eq_mul] <;> ring
    · simp [M, N, Matrix.one_apply, hij, smul_eq_mul] <;> ring
  have hker : N *ᵥ (1 : V → ℚ) = 0 := by
    rw [show N = (1 + p * p⁻¹ ^ 2) • (1 : Matrix V V ℚ) - p⁻¹ • A from rfl,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i
    have hr : (A *ᵥ (1 : V → ℚ)) i = p + 1 := by
      simpa [Matrix.mulVec, dotProduct] using hrows i
    simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hr] using hval
  obtain ⟨i⟩ := hn
  have hdet : N.det = 0 :=
    Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hker
      (i := i) (by simp)
  have hb : eval p⁻¹ (bassDenominator A p e) = 0 := by
    change evalRingHom p⁻¹ (((1 - X ^ 2) ^ e) * M.det) = 0
    rw [map_mul, RingHom.map_det, hmap, hdet, mul_zero]
  have hbase1 : p⁻¹ ≠ 1 := by
    intro h
    have he : p * p⁻¹ = 1 := mul_inv_cancel₀ hp0
    rw [h, mul_one] at he
    linarith
  have hbase2 : q * p⁻¹ ≠ 1 := by
    intro h
    apply hpq
    have he := congrArg (fun x : ℚ => x * p) h
    simpa [mul_assoc, inv_mul_cancel₀ hp0] using he.symm
  have hc : eval p⁻¹ (curveDenominator q d) ≠ 0 := by
    rw [curveDenominator, eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C]
    apply mul_ne_zero
    · intro h
      apply hbase1
      exact (pow_eq_one_iff_of_nonneg hpos.le (Nat.ne_of_gt (hd j))).mp (by linarith)
    · intro h
      apply hbase2
      exact (pow_eq_one_iff_of_nonneg (mul_nonneg hq.le hpos.le)
        (Nat.ne_of_gt (hd j))).mp (by linarith)
  apply hc
  rw [hEq, eval_mul, hb, mul_zero]
