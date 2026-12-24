import OMAReductions.R_oeis_a225775_R1

-- Step oeis-a225775.R1.H1: hypothesis H1 of reduction oeis-a225775.R1
-- Credit: @survexman
-- H1 := ∀ k : ℕ, (∃ x : ℕ, 1 ≤ x ∧ antisigma x = k ∧ antisigma (x + 1) = k) → (∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ antisigma n = k ∧ antisigma m = k)

theorem OMA.solution : OMA.R_oeis_a225775_R1.H1 := by
  intro k hk
  obtain ⟨x, hx, h1, h2⟩ := hk
  exact ⟨x, x + 1, hx, by omega, by omega, h1, h2⟩
