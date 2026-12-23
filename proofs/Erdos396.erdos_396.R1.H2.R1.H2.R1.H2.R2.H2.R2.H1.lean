import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2.H2.R2
-- Credit: @AaronChapman
-- H1 := ∀ i : ℕ, i < 18 →     19 ≤ (2431 * Nat.factorial 18) / (i + 1) ∧     ∀ q : ℕ, q.Prime → q ≤ 17 → q ∣ (2431 * Nat.factorial 18) / (i + 1)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2.H1 := by
  have key : ∀ i < 18, 19 ≤ (2431 * Nat.factorial 18) / (i + 1) ∧
      Nat.factorial 17 ∣ ((2431 * Nat.factorial 18) / (i + 1)) ^ 15 := by
    decide
  intro i hi
  obtain ⟨h1, h2⟩ := key i hi
  exact ⟨h1, fun q hp hle => hp.dvd_of_dvd_pow ((Nat.dvd_factorial hp.pos hle).trans h2)⟩

-- retrigger check-proof
