import OMAStatements.S_mo_352518

open OMA.S_mo_352518 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_352518.main := by
  refine ⟨fun c => irreducible_of_degree_eq_one (degree_X_add_C c), ?_,
    fun c => irreducible_of_degree_eq_one (degree_X_add_C c), ?_⟩
  · intro c
    constructor
    · intro h
      by_contra hc
      push_neg at hc
      have h2 : (2 : ℕ) ≤ (X ^ 2 + C c : Polynomial ℝ).natDegree := by
        rw [natDegree_X_pow_add_C]
      have h3 : (X ^ 2 + C c : Polynomial ℝ).natDegree ≤ 3 := by
        rw [natDegree_X_pow_add_C]; norm_num
      rw [irreducible_iff_roots_eq_zero_of_degree_le_three h2 h3] at h
      have hne : (X ^ 2 + C c : Polynomial ℝ) ≠ 0 := by
        intro h0
        rw [h0, natDegree_zero] at h2
        omega
      have hmem : √(-c) ∈ (X ^ 2 + C c : Polynomial ℝ).roots := by
        rw [mem_roots hne]
        simp only [IsRoot, eval_add, eval_pow,
          eval_X, eval_C]
        rw [Real.sq_sqrt (by linarith)]
        ring
      rw [h] at hmem
      simp at hmem
    · intro hc
      apply irreducible_of_degree_le_three_of_not_isRoot
      · rw [natDegree_X_pow_add_C]; simp
      · intro x hx
        simp only [IsRoot, eval_add, eval_pow,
          eval_X, eval_C] at hx
        nlinarith [sq_nonneg x]
  · intro c h
    have h1 := IsAlgClosed.degree_eq_one_of_irreducible ℂ h
    rw [degree_X_pow_add_C (by norm_num)] at h1
    norm_num at h1
