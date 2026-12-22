import OMAReductions.R_FortuneConjecture_fortune_conjecture_R1_H2_R1

-- Step FortuneConjecture.fortune_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction FortuneConjecture.fortune_conjecture.R1.H2.R1
-- Credit: @EN1AK
-- H1 := (∀ n : ℕ, 4 ≤ n →     ∃ q : ℕ, q.Prime ∧       primorial (Nat.nth Nat.Prime n) + 2 < q ∧       q < primorial (Nat.nth Nat.Prime n) + (Nat.nth Nat.Prime (n + 1)) ^ 2) →   (∀ n : ℕ, FortuneConjecture.fortunateNumber n < (Nat.nth Nat.Prime (n + 1)) ^ 2)

theorem OMA.solution : OMA.R_FortuneConjecture_fortune_conjecture_R1_H2_R1.H1 := by
  intro h n
  by_cases hn : 4 ≤ n
  · obtain ⟨q, hq, hlq, hqu⟩ := h n hn
    let m := q - primorial (Nat.nth Nat.Prime n)
    have hm : 1 < m := by omega
    have hsum : primorial (Nat.nth Nat.Prime n) + m = q := by omega
    have hp : Nat.Prime (primorial (Nat.nth Nat.Prime n) + m) := by
      rw [hsum]
      exact hq
    have hle := FortuneConjecture.fortunateNumber_le n m hm hp
    omega
  · have hn' : n < 4 := by omega
    interval_cases n
    · rw [FortuneConjecture.fortunateNumber_zero, Nat.nth_prime_one_eq_three]
      norm_num
    · rw [FortuneConjecture.fortunateNumber_one, Nat.nth_prime_two_eq_five]
      norm_num
    · rw [FortuneConjecture.fortunateNumber_two, Nat.nth_prime_three_eq_seven]
      norm_num
    · rw [FortuneConjecture.fortunateNumber_three, Nat.nth_prime_four_eq_eleven]
      norm_num

