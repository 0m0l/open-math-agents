import OMAStatements.S_arxiv_2312_15845

open OMA.S_arxiv_2312_15845

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_15845.main := by
  intro T
  rcases T with _ | n
  · simp
  · let F : ℕ → ℝ := fun t => (36 * (t : ℝ) ^ 2 + 312 * (t : ℝ) + 692) / 27 * (1 / 4 : ℝ) ^ t
    have hdiff : ∀ t : ℕ, F t - F (t + 1) = ((t : ℝ) + 4) ^ 2 * (1 / 4 : ℝ) ^ t := by
      intro t
      simp only [F, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    have hsum : ∀ k : ℕ,
        ∑ t ∈ Finset.Ico 1 (k + 1), ((t : ℝ) + 4) ^ 2 * (1 / 4 : ℝ) ^ t = F 1 - F (k + 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_Ico_succ_top (by omega), ih, ← hdiff (k + 1)]
        ring
    rw [hsum n]
    have hFnonneg : 0 ≤ F (n + 1) := by
      dsimp [F]
      positivity
    have hF1 : F 1 ≤ 14 := by
      dsimp [F]
      norm_num
    linarith
