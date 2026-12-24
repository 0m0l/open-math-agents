import OMAReductions.R_oeis_a388020_R1

/-!
For an odd primitive abundant number, doubling triples its divisor sum.
The bound at the largest odd divisor follows from the strict estimate
below. The even proper divisors reduce to proper divisors of the original
number, where the absence of an odd perfect number gives strictness.
-/

namespace OMA.R_oeis_a388020_R1_H2_R1

open OMA.S_oeis_a388020

/-- An odd primitive abundant number has divisor sum less than three times its value. -/
def H1 : Prop := ∀ m : ℕ, inA006038 m → sigma m < 3 * m

/-- The nonexistence of an odd perfect number. -/
def H2 : Prop := ∀ m : ℕ, Odd m → sigma m ≠ 2 * m

private theorem sigma_double {m : ℕ} (hm : Odd m) : sigma (2 * m) = 3 * sigma m := by
  simp only [sigma, ← ArithmeticFunction.sigma_one_apply]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hm.coprime_two_left]
  rw [show ArithmeticFunction.sigma 1 2 = 3 by decide]

theorem main : H1 → H2 → OMA.R_oeis_a388020_R1.H2 := by
  intro small notPerfect n hn
  obtain ⟨m, hm, rfl⟩ := hn
  have hmpos : 0 < m := by
    obtain ⟨k, hk⟩ := hm.1
    omega
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hm.1
    omega
  · rw [sigma_double hm.1]
    have ha := hm.2.1
    omega
  · intro d hd
    obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
    by_cases hodd : Odd d
    · have hdm : d ∣ m := hodd.coprime_two_right.dvd_of_dvd_mul_left hdvd
      rcases eq_or_lt_of_le (Nat.le_of_dvd hmpos hdm) with heq | hlt
      · rw [heq]
        exact small m hm
      · have hb := hm.2.2 d (Nat.mem_properDivisors.mpr ⟨hdm, hlt⟩)
        have hdp : 0 < d := by
          obtain ⟨k, hk⟩ := hodd
          omega
        omega
    · have heven : Even d := Nat.not_odd_iff_even.mp hodd
      obtain ⟨e, rfl⟩ := even_iff_two_dvd.mp heven
      have hem : e ∣ m := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (2 : ℕ)) hdvd
      have hel : e < m := by omega
      have heodd : Odd e := Odd.of_dvd_nat hm.1 hem
      have hle := hm.2.2 e (Nat.mem_properDivisors.mpr ⟨hem, hel⟩)
      have hlt : sigma e < 2 * e := lt_of_le_of_ne hle (notPerfect e heodd)
      rw [sigma_double heodd]
      omega

end OMA.R_oeis_a388020_R1_H2_R1
