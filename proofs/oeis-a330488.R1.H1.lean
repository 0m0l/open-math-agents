import OMAReductions.R_oeis_a330488_R1

-- Step oeis-a330488.R1.H1: hypothesis H1 of reduction oeis-a330488.R1
-- Credit: @pankajarm (maha1); two-witness gcd idea noted by @shino49.

theorem OMA.solution : OMA.R_oeis_a330488_R1.H1 := by
  intro ℓ hℓ
  by_cases h1 : ℓ ∣ 14535
  · refine ⟨14, by decide, ?_, ?_, ?_, ?_⟩
    · intro h2
      have hd : ℓ ∣ Nat.gcd 14535 14 := Nat.dvd_gcd h1 h2
      rw [show Nat.gcd 14535 14 = 1 by decide] at hd
      exact hℓ.not_dvd_one hd
    · intro h2
      have hd : ℓ ∣ Nat.gcd 14535 (18 * 14 - 1) := Nat.dvd_gcd h1 h2
      rw [show Nat.gcd 14535 (18 * 14 - 1) = 1 by decide] at hd
      exact hℓ.not_dvd_one hd
    · intro h2
      have hd : ℓ ∣ Nat.gcd 14535 (18 * 14 + 1) := Nat.dvd_gcd h1 h2
      rw [show Nat.gcd 14535 (18 * 14 + 1) = 1 by decide] at hd
      exact hℓ.not_dvd_one hd
    · intro h2
      have hd : ℓ ∣ Nat.gcd 14535 (37 * 14 + 8) := Nat.dvd_gcd h1 h2
      rw [show Nat.gcd 14535 (37 * 14 + 8) = 1 by decide] at hd
      exact hℓ.not_dvd_one hd
  · refine ⟨1, by decide, ?_, ?_, ?_, ?_⟩
    · exact hℓ.not_dvd_one
    · intro h
      exact h1 (dvd_trans h (by decide : 18 * 1 - 1 ∣ 14535))
    · intro h
      exact h1 (dvd_trans h (by decide : 18 * 1 + 1 ∣ 14535))
    · intro h
      exact h1 (dvd_trans h (by decide : 37 * 1 + 8 ∣ 14535))
