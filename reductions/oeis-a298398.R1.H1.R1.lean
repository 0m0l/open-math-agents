import OMAReductions.R_oeis_a298398_R1

-- Reduction oeis-a298398.R1.H1.R1 of step oeis-a298398.R1.H1
-- Credit: @EN1AK

namespace OMA.R_oeis_a298398_R1_H1_R1

/-- A Bunyakovsky-type prime value in an arithmetic progression. -/
def H1 : Prop :=
  ∀ a t : ℕ, Odd t → t.Prime → ∃ b : ℕ, Odd b ∧ 1 < b ∧ b % t = 1 ∧
    ((b ^ (2 ^ (a + 1)) + 1) / 2).Prime

/-- Halving preserves the congruence forced by the arithmetic progression. -/
def H2 : Prop :=
  ∀ b t N : ℕ, Odd b → Odd t → b % t = 1 → t ∣ (b ^ N + 1) / 2 - 1

theorem main : H1 → H2 → OMA.R_oeis_a298398_R1.H1 := by
  intro prime_value halve a t ht htp
  obtain ⟨b, hb, hb1, hbt, hp⟩ := prime_value a t ht htp
  refine ⟨b, hb, hb1, ?_⟩
  intro p hpp hp2 hdiv
  obtain ⟨v, hv⟩ := (hb.pow : Odd (b ^ (2 ^ (a + 1))))
  have heven : 2 ∣ b ^ (2 ^ (a + 1)) + 1 := by
    refine ⟨v + 1, ?_⟩
    rw [hv]
    ring
  have hhalf : p ∣ (b ^ (2 ^ (a + 1)) + 1) / 2 := by
    apply ((Nat.coprime_primes hpp Nat.prime_two).mpr hp2).dvd_of_dvd_mul_left
    rwa [Nat.mul_div_cancel' heven]
  have heq : p = (b ^ (2 ^ (a + 1)) + 1) / 2 :=
    (Nat.prime_dvd_prime_iff_eq hpp hp).mp hhalf
  rw [heq]
  exact halve b t (2 ^ (a + 1)) hb ht hbt

end OMA.R_oeis_a298398_R1_H1_R1
