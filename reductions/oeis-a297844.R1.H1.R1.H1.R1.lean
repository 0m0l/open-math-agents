import OMAReductions.R_oeis_a297844_R1_H1_R1

-- Reduction oeis-a297844.R1.H1.R1.H1.R1 of step oeis-a297844.R1.H1.R1.H1
-- Credit: @EN1AK

/-!
The even inputs which are either a power of two or twice an odd prime lead
to explicit binomial Thue equations.  The remaining inputs are kept separate.
-/

namespace OMA.R_oeis_a297844_R1_H1_R1_H1_R1

open Finset

/-- Even inputs outside the two factorization patterns whose divisor sums can
be expanded explicitly. -/
def H1 : Prop := ∀ cofactor root : ℕ, 2 < cofactor → Even cofactor →
  (∀ exponent : ℕ, cofactor ≠ 2 ^ exponent) →
  (∀ small : ℕ, small.Prime → Odd small → cofactor ≠ 2 * small) →
  (∑ divisor ∈ cofactor.divisors, divisor ^ 5) ≠ root ^ 5

/-- The power-of-two case as a binomial Thue equation. -/
def H2 : Prop := ∀ exponent root : ℕ, 2 ≤ exponent →
  31 * root ^ 5 + 1 ≠ 32 ^ (exponent + 1)

/-- The twice-prime case, with its necessary residue modulo 32. -/
def H3 : Prop := ∀ small root : ℕ, small.Prime → Odd small → small % 32 = 31 →
  33 * (1 + small ^ 5) ≠ root ^ 5

theorem main : H1 → H2 → H3 → OMA.R_oeis_a297844_R1_H1_R1.H1 := by
  intro remaining powerOfTwo twicePrime cofactor nontrivial parity restrict root equality
  by_cases power : ∃ exponent : ℕ, cofactor = 2 ^ exponent
  · obtain ⟨exponent, rfl⟩ := power
    have exponentLarge : 2 ≤ exponent := by
      by_contra! smallExponent
      have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (show exponent ≤ 1 by omega)
      norm_num at bound
      omega
    have sumFormula : (∑ divisor ∈ (2 ^ exponent).divisors, divisor ^ 5) =
        ∑ index ∈ range (exponent + 1), 32 ^ index := by
      rw [Nat.sum_divisors_prime_pow Nat.prime_two]
      apply sum_congr rfl
      intro index _
      calc
        (2 ^ index) ^ 5 = 2 ^ (index * 5) := (pow_mul 2 index 5).symm
        _ = 2 ^ (5 * index) := by rw [Nat.mul_comm]
        _ = (2 ^ 5) ^ index := pow_mul 2 5 index
        _ = 32 ^ index := by norm_num
    rw [sumFormula] at equality
    have geometric := geom_sum_mul_of_one_le (by decide : 1 ≤ (32 : ℕ)) (exponent + 1)
    rw [equality] at geometric
    norm_num at geometric
    rw [pow_succ 32 exponent] at geometric
    have positive : 0 < 32 ^ exponent * 32 :=
      mul_pos (pow_pos (by decide) _) (by decide)
    apply powerOfTwo exponent root exponentLarge
    rw [pow_succ 32 exponent]
    omega
  · by_cases semiprime : ∃ small : ℕ, small.Prime ∧ Odd small ∧ cofactor = 2 * small
    · obtain ⟨small, prime, odd, rfl⟩ := semiprime
      have greater : 2 < small := by
        have := prime.two_le
        obtain ⟨half, equation⟩ := odd
        omega
      have sumFormula : (∑ divisor ∈ (2 * small).divisors, divisor ^ 5) =
          33 * (1 + small ^ 5) := by
        rw [Nat.mul_comm 2 small,
          OMA.R_oeis_a297844_R1_H1_R1.ordinary_separated small 2 prime (by decide) greater,
          OMA.R_oeis_a297844_R1_H1_R1.two_sigma]
        ring
      apply twicePrime small root prime odd (restrict small prime odd rfl)
      rw [← sumFormula]
      exact equality
    · exact remaining cofactor root nontrivial parity
        (fun exponent equation => power ⟨exponent, equation⟩)
        (fun small prime odd equation => semiprime ⟨small, prime, odd, equation⟩) equality

end OMA.R_oeis_a297844_R1_H1_R1_H1_R1
