import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H1_R1

-- Step JugglerConjecture.juggler_conjecture.R2.H1.R1.H1: hypothesis H1 of reduction JugglerConjecture.juggler_conjecture.R2.H1.R1
-- Credit: @saundersashley201
-- H1 := (∀ n : ℕ, 0 < n → ∃ B : ℕ, ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ jugglerStep^[k] n ≤ B) →   (∀ n : ℕ, 0 < n →     ¬ Filter.Tendsto (fun k : ℕ => jugglerStep^[k] n) Filter.atTop Filter.atTop)

theorem OMA.solution : OMA.R_JugglerConjecture_juggler_conjecture_R2_H1_R1.H1 := by
  intro h n hn htend
  obtain ⟨B, hB⟩ := h n hn
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htend (B + 1))
  obtain ⟨k, hkK, hkB⟩ := hB K
  have := hK k hkK
  omega
