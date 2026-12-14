import OMAStatements.S_oeis_a014076

-- Credit: @kellykeegan575-code
-- Separate a lower sieve estimate from an upper bound on balanced semiprimes.
namespace OMA.R_oeis_a014076_R1

open Finset OMA.S_oeis_a014076

/-- On arbitrarily large dyadic intervals, count primes whose shift by two
has no prime divisor at most the cube root of 2N+2. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
    (3/2 : ℝ) * N / (Real.log N) ^ 2 <
      (((Ioc N (2*N)).filter fun p => p.Prime ∧ 2*N+2 < (p+2).minFac ^ 3).card : ℝ)

/-- Count shifted semiprimes with both factors above the same cutoff.
Equal prime factors are allowed. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    (((Ioc N (2*N)).filter fun p => p.Prime ∧
      ∃ d ∈ range (2*N+3), ∃ q ∈ range (2*N+3),
        d.Prime ∧ q.Prime ∧ p+2 = d*q ∧ d ≤ q ∧ 2*N+2 < d^3).card : ℝ)
      ≤ (3/2 : ℝ) * N / (Real.log N) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a014076.main := by
  intro lower upper
  obtain ⟨B, bound⟩ := upper
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨N, hN, many⟩ := lower (B+b+3)
  have gap := (bound N (by omega)).trans_lt many
  norm_cast at gap
  obtain ⟨p, hp, avoid⟩ := Set.not_subset.mp (mt card_le_card (not_le.mpr gap))
  obtain ⟨mem, prime, rough⟩ := mem_filter.mp hp
  obtain ⟨lo, hi⟩ := mem_Ioc.mp mem
  have twin : (p+2).Prime := by
    by_contra composite
    let d := (p+2).minFac
    have hd : d.Prime := Nat.minFac_prime (by omega)
    obtain ⟨q, eq⟩ := Nat.minFac_dvd (p+2)
    change p+2 = d*q at eq
    have sq : d*d ≤ p+2 := by
      rw [← pow_two]
      exact Nat.minFac_sq_le_self (by omega) composite
    have le : d ≤ q := le_of_mul_le_mul_left (sq.trans_eq eq) hd.pos
    have hq : q.Prime := by
      by_contra bad
      have q2 := hd.two_le.trans le
      have hmin : d ≤ q.minFac := Nat.minFac_le_of_dvd
        (Nat.minFac_prime (by omega : q ≠ 1)).two_le
        ((Nat.minFac_dvd q).trans (show q ∣ p+2 from ⟨d, by rw [eq, mul_comm]⟩))
      have cube : d^3 ≤ p+2 := calc
        d^3 = d * d^2 := by ring
        _ ≤ d*q := Nat.mul_le_mul_left d
          ((Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) bad))
        _ = p+2 := eq.symm
      exact (not_lt_of_ge (cube.trans (by omega : p+2 ≤ 2*N+2))) rough
    have qle : q ≤ p+2 := Nat.le_of_dvd (by omega) ⟨d, by rw [eq, mul_comm]⟩
    exact avoid (mem_filter.mpr ⟨mem, prime, d, mem_range.mpr (by omega),
      q, mem_range.mpr (by omega), hd, hq, eq, le, rough⟩)
  refine ⟨3*p, ?_, by omega⟩
  have oddMul (q : ℕ) (hq : q.Prime) (large : 2 < q) : IsOddNonPrime (3*q) :=
    ⟨(show Odd 3 by decide).mul (hq.odd_of_ne_two (by omega)),
      Nat.not_prime_mul (by decide) (by omega)⟩
  refine ⟨oddMul p prime (by omega), ?_, dvd_mul_right _ _, ?_, ?_⟩
  · rw [show 3*p+6 = 3*(p+2) by omega]
    exact oddMul _ twin (by omega)
  · rwa [show 3*p/3 = p by omega]
  · rwa [show (3*p+6)/3 = p+2 by omega]

end OMA.R_oeis_a014076_R1
