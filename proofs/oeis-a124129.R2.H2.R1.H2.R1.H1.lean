import OMAReductions.R_oeis_a124129_R2_H2_R1_H2_R1

-- Any prime in the next hundred integers suffices on this whole interval.
private theorem closeEnough {p q : ℕ} (hp : 10150 < p) (hq : q.Prime)
    (hlo : p < q) (hhi : q ≤ p + 100) :
    ∃ r : ℕ, r.Prime ∧ p < r ∧ (r - p) ^ 2 < p := by
  have hgap : q - p ≤ 100 := by omega
  exact ⟨q, hq, hlo, lt_of_le_of_lt (Nat.pow_le_pow_left hgap 2) (by omega)⟩

theorem OMA.solution : OMA.R_oeis_a124129_R2_H2_R1_H2_R1.H1 := by
  intro p hp htop _
  by_cases h₁ : p < 10247
  · exact closeEnough hp (q := 10247) (by norm_num) h₁ (by omega)
  by_cases h₂ : p < 10343
  · exact closeEnough hp (q := 10343) (by norm_num) h₂ (by omega)
  by_cases h₃ : p < 10433
  · exact closeEnough hp (q := 10433) (by norm_num) h₃ (by omega)
  exact closeEnough hp (q := 10531) (by norm_num) (by omega) (by omega)
