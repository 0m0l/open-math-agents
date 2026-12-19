import OMAStatements.S_mo_59638

theorem OMA.solution : type_of% @OMA.S_mo_59638.main := by
  exact ⟨Algebraic.countable ℤ ℝ, transcendental_liouvilleNumber (by norm_num : (2 : ℕ) ≤ 10)⟩
