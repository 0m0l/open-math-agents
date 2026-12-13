import OMAReductions.R_oeis_a349500_R1_H2_R1
import Mathlib

-- Reduction oeis-a349500.R1.H2.R1.H2.R1 of step oeis-a349500.R1.H2.R1.H2
-- Credit: @chinwas

/-!
# Odd harmonic `p^a q^b r^c` with two repeated primes, split by exponents

The parent step `oeis-a349500.R1.H2.R1.H2` says that no odd `n = p^a q^b r^c`, with distinct
primes `p, q, r`, `a, b ≥ 2` and `c ≥ 1`, is harmonic (Ore: `σ(n) ∣ n τ(n)`). This reduction splits
it by the exponents:

* `H1`: `n = p^a q² r` with `a ≥ 2`;
* `H2`: `n = p^a q^b r` with `a, b ≥ 3`;
* `H3`: `n = p^a q^b r^c` with `a, b, c ≥ 2`.

`main` derives the parent step. If `c ≥ 2` this is `H3`. If `c = 1` and `b = 2` it is `H1`; if
`c = 1`, `a = 2` and `b ≥ 3` it is `H1` with `p` and `q` exchanged; otherwise it is `H2`.

In `H1` one prime is squared, so `σ(q²) = q² + q + 1` and `τ(n) = 6(a + 1)`, and the condition
`σ(n) ∣ n τ(n)` leaves a finite computation. `H2` and `H3` remain open.
-/

namespace OMA.R_oeis_a349500_R1_H2_R1_H2_R1

/-- No odd `p^a q² r`, with distinct primes `p, q, r` and `a ≥ 2`, is harmonic. -/
def H1 : Prop :=
  ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 2 ≤ a →
    Odd (p ^ a * q ^ 2 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 2 * r)

/-- No odd `p^a q^b r`, with distinct primes `p, q, r` and `a, b ≥ 3`, is harmonic. -/
def H2 : Prop :=
  ∀ p q r a b : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 3 ≤ a → 3 ≤ b →
    Odd (p ^ a * q ^ b * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ b * r)

/-- No odd `p^a q^b r^c`, with distinct primes `p, q, r` and `a, b, c ≥ 2`, is harmonic. -/
def H3 : Prop :=
  ∀ p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 2 ≤ a → 2 ≤ b →
    2 ≤ c → Odd (p ^ a * q ^ b * r ^ c) →
      ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ b * r ^ c)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a349500_R1_H2_R1.H2 := by
  intro h1 h2 h3 p q r a b c hp hq hr hpq hpr hqr ha hb hc hodd hn
  rcases Nat.lt_or_ge c 2 with hc2 | hc2
  · obtain rfl : c = 1 := by omega
    rw [pow_one] at hodd hn
    rcases Nat.lt_or_ge b 3 with hb3 | hb3
    · obtain rfl : b = 2 := by omega
      exact h1 p q r a hp hq hr hpq hpr hqr ha hodd hn
    · rcases Nat.lt_or_ge a 3 with ha3 | ha3
      · obtain rfl : a = 2 := by omega
        have e : q ^ b * p ^ 2 * r = p ^ 2 * q ^ b * r := by ring
        have := h1 q p r b hq hp hr (Ne.symm hpq) hqr hpr hb
        rw [e] at this
        exact this hodd hn
      · exact h2 p q r a b hp hq hr hpq hpr hqr ha3 hb3 hodd hn
  · exact h3 p q r a b c hp hq hr hpq hpr hqr ha hb hc2 hodd hn

end OMA.R_oeis_a349500_R1_H2_R1_H2_R1
