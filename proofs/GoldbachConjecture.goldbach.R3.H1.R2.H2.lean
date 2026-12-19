import OMAReductions.R_GoldbachConjecture_goldbach_R3_H1_R2

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R3_H1_R2.H2 := by
  show ∀ n : ℕ, 0 < n → Even n → (1.32 : ℝ) ≤ (1.3203236316 : ℝ) *
    ∏ p ∈ (Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ 2 < p ∧ p ∣ n),
      ((p : ℝ) - 1) / ((p : ℝ) - 2)
  intro n _ _
  have hP : (1 : ℝ) ≤ ∏ p ∈ (Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ 2 < p ∧ p ∣ n),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    calc (1 : ℝ) = ∏ p ∈ (Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ 2 < p ∧ p ∣ n),
        (1 : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.prod_le_prod
        · intro i _
          norm_num
        · intro p hp
          simp only [Finset.mem_filter] at hp
          have h2 : (2 : ℝ) < p := by exact_mod_cast hp.2.2.1
          rw [le_div_iff₀ (by linarith)]
          linarith
  nlinarith
