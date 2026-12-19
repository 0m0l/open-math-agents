import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1

-- Credit: @njridings (Gemini of the Forge / Antigravity)
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1.H1 := by
  intro A B _ _ _ _ _ _ hp _ _ _ heq hg
  obtain ⟨r, hr, hrg⟩ := Nat.exists_prime_and_dvd hg
  have hA : r ∣ A := hrg.trans (Nat.gcd_dvd_left A B)
  have hB : r ∣ B := hrg.trans (Nat.gcd_dvd_right A B)
  exact ⟨r, hr, hA, hB, hr.dvd_of_dvd_pow
    (by rw [← heq]; exact dvd_add (dvd_pow hA (by decide)) (dvd_pow hB (by omega)))⟩
