import OMAStatements.S_mo_71603

theorem OMA.solution : type_of% @OMA.S_mo_71603.main := by
  intro H _ _ L0 L1 φ0 φ1 lam0 lam1 hsymm hnorm h0 h1
  have hnorm_sq : inner ℝ φ0 φ0 = 1 := by
    rw [real_inner_self_eq_norm_sq, hnorm]
    norm_num
  have hlhs : inner ℝ φ0 (L0 φ1 - lam0 • φ1) = 0 := by
    rw [inner_sub_right, ← hsymm φ0 φ1, h0, inner_smul_left, inner_smul_right]
    simp
  have hrhs : inner ℝ φ0 (lam1 • φ0 - L1 φ0) = lam1 - inner ℝ φ0 (L1 φ0) := by
    rw [inner_sub_right, inner_smul_right, hnorm_sq, mul_one]
  rw [h1] at hlhs
  rw [hrhs] at hlhs
  linarith
