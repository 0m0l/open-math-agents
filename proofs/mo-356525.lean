import OMAStatements.S_mo_356525

-- Credit: @xor2k (first proof, Hermitian average and cancellation)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/343341
-- Credit: @a458312 (shorter proof)
open Matrix
open scoped ComplexOrder ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_356525.main := by
  intro n G _ _ ρ g q hq s hs t
  have hq' : 0 < q := by linarith
  have nz (x : G) : (1 - t • (ρ x).val).det ≠ 0 := by
    let m := Fintype.card G
    have e := congrArg Matrix.det (mul_neg_geom_sum (t • (ρ x).val) m)
    rw [det_mul, smul_pow, ← Units.val_pow_eq_pow_val, ← map_pow,
      show x^m = 1 from pow_card_eq_one, map_one, Units.val_one,
      show (1 : Matrix (Fin n) (Fin n) ℂ) - t^m • 1 = (1 - t^m) • (1 : Matrix (Fin n) (Fin n) ℂ) by rw [sub_smul, one_smul], det_smul, det_one, mul_one] at e
    intro hz
    rw [hz, zero_mul] at e
    have ht : ‖t‖ < 1 := by
      unfold t
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hq', Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
    have h := pow_lt_one₀ (norm_nonneg t) ht (Fintype.card_pos (α:=G)).ne'
    rw [← norm_pow, ← sub_eq_zero.mp (eq_zero_of_pow_eq_zero e.symm), norm_one] at h
    exact lt_irrefl _ h
  refine ⟨nz g, by rw [← map_inv]; exact nz _, ?_, ?_⟩
  · rw [map_inv, ← LinearMap.det_toLin']
    conv_rhs => rw [← LinearMap.det_dualMap]
    congr 2
    ext f v
    simp [LinearMap.dualMap_apply]
  · have c : star ((q : ℂ)^(-star s)) = t := by
      simpa [t, Complex.star_def] using (Complex.conj_cpow (q:ℂ) (-s)
        (by rw [Complex.arg_ofReal_of_nonneg hq'.le]; exact Real.pi_pos.ne)).symm
    rw [star_inv₀, ← det_conjTranspose, conjTranspose_sub,
        conjTranspose_one, conjTranspose_smul, c]
    let A (x : G) := (ρ x).valᴴ * (ρ x).val
    let M := ∑ x, A x
    have p : M.PosDef := by
      refine posDef_sum Finset.univ_nonempty fun x _ => ?_
      simpa [A] using PosDef.one.conjTranspose_mul_mul_same
        (mulVec_injective_of_isUnit (ρ x).isUnit)
    have h : (ρ g).valᴴ * M * (ρ g).val = M := by
      unfold M
      rw [Matrix.mul_sum, Matrix.sum_mul]
      exact Eq.trans (by simp [A, conjTranspose_mul, mul_assoc]) (Equiv.sum_comp (Equiv.mulRight g) A)
    have e : (ρ g).valᴴ * M = M * ((ρ g)⁻¹).val := by
      simpa [mul_assoc] using congrArg (· * ((ρ g)⁻¹).val) h
    congr 1
    apply mul_left_cancel₀ p.det_pos.ne'
    rw [← det_mul, mul_comm M.det, ← det_mul]
    simp [mul_sub, sub_mul, e]
