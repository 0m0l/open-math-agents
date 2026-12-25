import OMAReductions.R_OeisA34693_exists_k_stronger_R2_H2_R1

-- Step OeisA34693.exists_k_stronger.R2.H2.R1.H1: hypothesis H1 of reduction OeisA34693.exists_k_stronger.R2.H2.R1
-- Credit: @mattdax
-- H1 := ∀ n : ℕ, 0 < n → n = 1 → ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime

private lemma witness_one {n : ℕ} (hn : 0 < n) (hp : (n + 1).Prime) :
    ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime := by
  exact ⟨1, by simpa using (pow_pos hn 3), by simpa using hp⟩

theorem OMA.solution : OMA.R_OeisA34693_exists_k_stronger_R2_H2_R1.H1 := by
  intro n hn he
  subst n
  exact witness_one hn Nat.prime_two

