import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2_H3_R1

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2_H3_R1.H2 := by
  intro a ha _
  obtain ⟨k, rfl⟩ : ∃ k, a = k+1 := ⟨a-1, by omega⟩
  have hodd : Odd (2^(k+1)+1 : ℕ) := by
    refine ⟨2^k, ?_⟩
    rw [pow_succ]
    omega
  refine ⟨Nat.factorization_eq_zero_of_not_dvd ?_, hodd⟩
  exact fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (by simpa [add_comm] using h))

