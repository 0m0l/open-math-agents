import OMAStatements.S_oeis_a237594

/-!
Reduction of OEIS A237594 (Zhi-Wei Sun's conjecture: every prime p > 3 has a prime
q < p/2 such that the Bell number B(q) is a primitive root modulo p) to the finite
range 3 < p <= 1000 (166 primes) and a strengthened open tail p > 1000 where none of
B(2) = 2, B(3) = 5, B(5) = 52, B(7) = 877 is a primitive root modulo p.
-/
-- Credit: @gblacher2

open OMA.S_oeis_a237594

namespace OMA.R_oeis_a237594_R1

private lemma iic_eq_range (n : ℕ) : Finset.Iic n = Finset.range (n + 1) := by
  ext k; simp only [Finset.mem_Iic, Finset.mem_range]; omega

private lemma bell_2 : Nat.bell 2 = 2 := by
  have h0 : Nat.bell 0 = 1 := Nat.bell_zero
  have h1 : Nat.bell 1 = 1 := by rw [Nat.bell_succ, iic_eq_range]; simp [h0]
  rw [Nat.bell_succ, iic_eq_range]; simp [Finset.sum_range_succ, h0, h1]

private lemma bell_3 : Nat.bell 3 = 5 := by
  have h0 : Nat.bell 0 = 1 := Nat.bell_zero
  have h1 : Nat.bell 1 = 1 := by rw [Nat.bell_succ, iic_eq_range]; simp [h0]
  have h2 : Nat.bell 2 = 2 := bell_2
  rw [Nat.bell_succ, iic_eq_range]; simp [Finset.sum_range_succ, h0, h1, h2]

private lemma bell_5 : Nat.bell 5 = 52 := by
  have h0 : Nat.bell 0 = 1 := Nat.bell_zero
  have h1 : Nat.bell 1 = 1 := by rw [Nat.bell_succ, iic_eq_range]; simp [h0]
  have h2 : Nat.bell 2 = 2 := bell_2
  have h3 : Nat.bell 3 = 5 := bell_3
  have h4 : Nat.bell 4 = 15 := by
    rw [Nat.bell_succ, iic_eq_range]; simp [Finset.sum_range_succ, h0, h1, h2, h3]
  rw [Nat.bell_succ, iic_eq_range]; simp [Finset.sum_range_succ, h0, h1, h2, h3, h4]; decide

private lemma bell_7 : Nat.bell 7 = 877 := by
  have h0 : Nat.bell 0 = 1 := Nat.bell_zero
  have h1 : Nat.bell 1 = 1 := by rw [Nat.bell_succ, iic_eq_range]; simp [h0]
  have h2 : Nat.bell 2 = 2 := bell_2
  have h3 : Nat.bell 3 = 5 := bell_3
  have h4 : Nat.bell 4 = 15 := by
    rw [Nat.bell_succ, iic_eq_range]; simp [Finset.sum_range_succ, h0, h1, h2, h3]
  have h5 : Nat.bell 5 = 52 := bell_5
  have h6 : Nat.bell 6 = 203 := by
    rw [Nat.bell_succ, iic_eq_range]; simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5]; decide
  rw [Nat.bell_succ, iic_eq_range]; simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6]; decide

/-- The finite range 3 < p <= 1000. -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 1000 → Nat.Prime p → 3 < p →
    ∃ q : ℕ, Nat.Prime q ∧ 2 * q < p ∧ IsPrimitiveRootMod (Nat.bell q) p

/-- The strengthened open tail: primes p > 1000 for which B(2)=2, B(3)=5, B(5)=52, B(7)=877 are not primitive roots. -/
def H2 : Prop :=
  ∀ p : ℕ, 1000 < p → Nat.Prime p →
    ¬ IsPrimitiveRootMod 2 p →
    ¬ IsPrimitiveRootMod 5 p →
    ¬ IsPrimitiveRootMod 52 p →
    ¬ IsPrimitiveRootMod 877 p →
    ∃ q : ℕ, Nat.Prime q ∧ 2 * q < p ∧ IsPrimitiveRootMod (Nat.bell q) p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237594.main := by
  intro h1 h2 p hp h3
  rcases Nat.lt_or_ge 1000 p with hgt | hle
  · by_cases hr2 : IsPrimitiveRootMod 2 p
    · exact ⟨2, Nat.prime_two, by omega, by rwa [bell_2]⟩
    · by_cases hr3 : IsPrimitiveRootMod 5 p
      · exact ⟨3, Nat.prime_three, by omega, by rwa [bell_3]⟩
      · by_cases hr5 : IsPrimitiveRootMod 52 p
        · exact ⟨5, by norm_num, by omega, by rwa [bell_5]⟩
        · by_cases hr7 : IsPrimitiveRootMod 877 p
          · exact ⟨7, by norm_num, by omega, by rwa [bell_7]⟩
          · exact h2 p hgt hp hr2 hr3 hr5 hr7
  · exact h1 p hle hp h3

end OMA.R_oeis_a237594_R1
