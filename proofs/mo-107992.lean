import OMAStatements.S_mo_107992

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107992.main) := by
  intro h
  obtain ⟨B, hB⟩ := h 1 2 1 1 (by norm_num) (by norm_num)
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  let z := max 1 (B + 1)
  have hz : 1 ≤ z := le_max_left _ _
  have hzB : B + 1 ≤ z := le_max_right _ _
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![z • e, (-z) • e]
  have hc : ‖(1 / 4 : ℝ) • e - (-1 / 4 : ℝ) • e‖ < 1 := by
    rw [← sub_smul, norm_smul, he]
    norm_num
  have hmax₁ (j : Fin 2) :
      inner ℝ ((1 / 4 : ℝ) • e) (x j) ≤ inner ℝ ((1 / 4 : ℝ) • e) (x 0) := by
    fin_cases j <;> simp [x, real_inner_smul_left, real_inner_smul_right, he] <;> linarith
  have hmax₂ (j : Fin 2) :
      inner ℝ ((-1 / 4 : ℝ) • e) (x j) ≤ inner ℝ ((-1 / 4 : ℝ) • e) (x 1) := by
    fin_cases j <;> simp [x, real_inner_smul_left, real_inner_smul_right, he] <;> linarith
  have hb := hB x x _ _ 0 1 hc (fun j => by simp) hmax₁ hmax₂
  change ‖z • e - (-z) • e‖ ≤ B at hb
  rw [← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hb
  linarith
