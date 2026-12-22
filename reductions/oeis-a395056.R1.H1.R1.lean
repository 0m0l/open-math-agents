import OMAReductions.R_oeis_a395056_R1

-- Reduction oeis-a395056.R1.H1.R1 of step oeis-a395056.R1.H1
-- Credit: @EN1AK

/-!
# Separate Goldbach's main assertion from its distinctness condition

The first hypothesis is bounded binary Goldbach without the extra requirement that the two primes
be distinct.  After applying it, equal summands are possible only when the target is twice a prime.
The second hypothesis handles precisely that residual family, so neither hypothesis mentions the
other and the assembly below is purely logical.
-/

namespace OMA.R_oeis_a395056_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 8 ≤ m → m ≤ 4000000000000000000 → Even m →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 8 ≤ 2 * p → 2 * p ≤ 4000000000000000000 →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p

theorem main : H1 → H2 → OMA.R_oeis_a395056_R1.H1 := by
  intro goldbach twice_prime m hm_lower hm_upper hm_even
  obtain ⟨p, q, hp, hq, hpq⟩ := goldbach m hm_lower hm_upper hm_even
  by_cases h : p = q
  · subst q
    obtain ⟨r, s, hr, hs, hrs, hrs_sum⟩ :=
      twice_prime p hp (by omega) (by omega)
    exact ⟨r, s, hr, hs, hrs, by omega⟩
  · exact ⟨p, q, hp, hq, h, hpq⟩

end OMA.R_oeis_a395056_R1_H1_R1
