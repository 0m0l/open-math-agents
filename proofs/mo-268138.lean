import OMAStatements.S_mo_268138

theorem OMA.solution : type_of% @OMA.S_mo_268138.main := by
  intro a h0 hrec
  have key : ∀ n, a n = (Nat.centralBinom n : ℚ) := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [hrec, ih]
      have hn : ((n:ℚ) + 1) ≠ 0 := by positivity
      have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.succ_mul_centralBinom_succ n)
      push_cast at h
      rw [div_mul_eq_mul_div, div_eq_iff hn]
      linear_combination (-1:ℚ) * h
  exact ⟨key, fun n => ⟨Nat.centralBinom n, by rw [key]; norm_cast⟩⟩
