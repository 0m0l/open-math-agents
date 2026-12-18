import OMAStatements.S_mo_187636

open Matrix Finset

theorem OMA.solution : type_of% @OMA.S_mo_187636.main := by
  intro p n C _
  let K := ∑ i, ∑ j, C i j ^ 2
  have energy (v : Fin n → ℝ) : (C *ᵥ v) ⬝ᵥ (C *ᵥ v) ≤ K * (v ⬝ᵥ v) := by
    simp only [K, dotProduct, ← sq]
    rw [sum_mul]
    exact sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq univ (C i) v
  let t := (Real.sqrt (1+K))⁻¹
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have htK : t * t * (1+K) = 1 := by
    dsimp [t]
    rw [← mul_inv, ← sq, Real.sq_sqrt (by linarith), inv_mul_cancel₀ (by linarith)]
  refine ⟨⟨ht, .of_dotProduct_mulVec_nonneg (isHermitian_one.sub ?_) ?_⟩, ?_⟩
  · exact isHermitian_conjTranspose_mul_self _
  · intro v
    simp only [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec,
      dotProduct_transpose_mulVec, Matrix.smul_mul, smul_mulVec, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    change 0 ≤ v ⬝ᵥ v - t * (t * ((C *ᵥ v) ⬝ᵥ (C *ᵥ v)))
    have hv : 0 ≤ v ⬝ᵥ v := by simpa only [dotProduct, ← sq] using
      (sum_nonneg fun i _ => sq_nonneg (v i))
    nlinarith only [mul_nonneg (mul_nonneg ht.le ht.le) hv,
      mul_le_mul_of_nonneg_left (energy v) (mul_nonneg ht.le ht.le),
      congrArg (· * (v ⬝ᵥ v)) htK]
  · intro u v e he
    have h := sum_le_sum (s := univ) fun i _ =>
      show 2 * e * (u i * (C *ᵥ v) i) ≤ e^2 * (u i * u i) + (C *ᵥ v) i * (C *ᵥ v) i
        by nlinarith [sq_nonneg (e * u i - (C *ᵥ v) i)]
    simp only [sum_add_distrib, ← mul_sum] at h
    change 2 * (u ⬝ᵥ (C *ᵥ v)) ≤ e * (u ⬝ᵥ u) + K/e * (v ⬝ᵥ v)
    field_simp
    dsimp only [dotProduct] at *
    nlinarith only [h, energy v]

