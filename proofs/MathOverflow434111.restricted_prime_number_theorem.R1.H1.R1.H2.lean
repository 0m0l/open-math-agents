import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_R1_H1_R1

-- Step MathOverflow434111.restricted_prime_number_theorem.R1.H1.R1.H2: hypothesis H2 of reduction MathOverflow434111.restricted_prime_number_theorem.R1.H1.R1
-- Credit: @circular-reference-101

theorem mo434111_nth_gt_two {i : ℕ} (hi : 1 ≤ i) : 2 < Nat.nth Nat.Prime i := by
  have h := Nat.nth_strictMono Nat.infinite_setOf_prime (show 0 < i by omega)
  rwa [Nat.nth_prime_zero_eq_two] at h

theorem mo434111_parity : ∀ k : ℕ, 1 ≤ k →
    MathOverflow434111.S k % 2 = (k - 1) % 2 ∧ 2 ≤ MathOverflow434111.S k
  | 0, h => absurd h (by omega)
  | 1, _ => by simp [MathOverflow434111.S, Nat.nth_prime_zero_eq_two]
  | k + 2, _ => by
    obtain ⟨ih1, ih2⟩ := mo434111_parity (k + 1) (by omega)
    have hS : MathOverflow434111.S (k + 2) =
        MathOverflow434111.S (k + 1) + Nat.nth Nat.Prime (k + 1) := by
      simp [MathOverflow434111.S, Finset.sum_range_succ]
    have hgt := mo434111_nth_gt_two (i := k + 1) (by omega)
    have hodd : Nat.nth Nat.Prime (k + 1) % 2 = 1 := by
      rcases (Nat.prime_nth_prime (k + 1)).eq_two_or_odd with h | h
      · omega
      · exact h
    rw [hS]
    omega

theorem OMA.solution :
    OMA.R_MathOverflow434111_restricted_prime_number_theorem_R1_H1_R1.H2 := by
  intro k hk hp
  obtain ⟨h1, h2⟩ := mo434111_parity k (by omega)
  have hS : MathOverflow434111.S k =
      MathOverflow434111.S (k - 1) + Nat.nth Nat.Prime (k - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp [MathOverflow434111.S, Finset.sum_range_succ]
  have h3 := (mo434111_parity (k - 1) (by omega)).2
  have hgt := mo434111_nth_gt_two (i := k - 1) (by omega)
  rcases hp.eq_two_or_odd with h | h
  · omega
  · rw [Nat.even_iff]
    omega
