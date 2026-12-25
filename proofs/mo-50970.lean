import OMAStatements.S_mo_50970

theorem OMA.solution : type_of% @OMA.S_mo_50970.main := by
  refine ⟨fun d u v p hd h => ⟨by nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ d) (sq_nonneg v)],
    fun hv => by nlinarith [mul_pos (by linarith : (0 : ℤ) < d) (by positivity : 0 < v ^ 2)]⟩,
    fun _ _ _ _ _ => by ring, fun d u v T hd => ?_, fun α T => ?_⟩
  · have hs : (⟨0, Real.sqrt (d : ℝ)⟩ : ℂ) * ⟨0, Real.sqrt (d : ℝ)⟩ = -(d : ℂ) := by
      apply Complex.ext <;> simp [Real.mul_self_sqrt (by exact_mod_cast hd : (0 : ℝ) ≤ d)]
    dsimp only
    push_cast
    linear_combination (-(v : ℂ) ^ 2 * (T : ℂ) ^ 2) * hs
  · linear_combination (-T) * (by rw [Complex.add_conj]; push_cast; ring :
      α + starRingEnd ℂ α = 2 * (α.re : ℂ)) + T ^ 2 * Complex.mul_conj α
