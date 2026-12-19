import OMAStatements.S_mo_75730

open Matrix OMA.S_mo_75730 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75730.main) := by
  intro h
  have huniv : ∀ c : Fin 2 → ℝ, ellipsoid 0 c = Set.univ := by
    intro c; ext x; simp [ellipsoid, quadratic]
  obtain ⟨A, z, hA, hsub, -⟩ := h 0 0 0 (Pi.single 0 1) PosSemidef.zero PosSemidef.zero
    (by intro h; have := congrFun h 0; simp at this)
    (by rw [huniv]; simp) (by rw [huniv]; simp) (by rw [huniv, huniv]; simp)
  have hpos : 0 < A 0 0 := hA.diag_pos
  set k : ℝ := 1 + 1 / A 0 0
  have hk : 1 ≤ k := by have : 0 < 1 / A 0 0 := by positivity
                        linarith
  have hmem := hsub (show z + Pi.single 0 k ∈ ellipsoid 0 0 ∩ ellipsoid 0 (Pi.single 0 1) by
    rw [huniv, huniv]; simp)
  simp only [ellipsoid, quadratic, add_sub_cancel_left] at hmem
  simp [dotProduct, mulVec, Pi.single_apply] at hmem
  have h1 : k * A 0 0 = A 0 0 + 1 := by simp only [k]; field_simp
  nlinarith [mul_le_mul_of_nonneg_right hk (le_of_lt (mul_pos hpos (by linarith : (0:ℝ) < k)))]
