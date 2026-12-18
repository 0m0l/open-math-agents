import OMAStatements.S_mo_397280

theorem OMA.solution : type_of% @OMA.S_mo_397280.main := by
  intro θ x hrec n
  induction n with
  | zero =>
    constructor <;> simp
  | succ k ih =>
    rcases ih with ⟨hlo, hhi⟩
    have hs0 : 0 ≤ Real.sin (Real.pi * (θ k + x k / 2)) ^ 2 := sq_nonneg _
    have hs1 : Real.sin (Real.pi * (θ k + x k / 2)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    rw [hrec k, pow_succ]
    constructor <;> linarith
